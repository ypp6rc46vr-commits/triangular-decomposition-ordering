import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace SqSign126

-- Padded indexing, three zero entries, then N entries, then anchor.
def bypass (H : ℕ → Bool) (x η : ℕ → ℚ) : ℕ → ℚ
  | 0 | 1 | 2 => 0
  | i+3 => if H (i+3) then η (i+3)-bypass H x η (i+2)-bypass H x η i else x (i+3)

def held (t : ℕ → ℕ) (n j : ℕ) : Bool :=
  decide (∃ r : Fin (n+1), j<r ∧ t r<t j)

theorem before (t : ℕ → ℕ) (inj : Function.Injective t) (n j i : ℕ)
    (ij : i<j) (jn : j≤n) (e : held t n i=false) : t i<t j := by
  by_contra! h
  have u : t j≠t i := inj.ne ij.ne'
  have a : held t n i=true := by
    unfold held
    exact decide_eq_true ⟨⟨j,by omega⟩,ij,show t j<t i by omega⟩
  simp [e] at a

theorem localize (t : ℕ → ℕ) (inj : Function.Injective t) (n j i : ℕ)
    (ij : i<j) (jn : j≤n) (x y η : ℕ → ℚ)
    (e : ∀ k,t k<t j → x k=y k) :
    bypass (held t n) x η i=bypass (held t n) y η i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 | 1 | 2 => rfl
    | a+3 =>
      rw [bypass,bypass,ih a (by omega) (by omega),ih (a+2) (by omega) (by omega)]
      split
      · rfl
      next h => rw [e _ (before t inj _ _ _ ij jn (by simpa using h))]

theorem recovered (H : ℕ → Bool) (x η : ℕ → ℚ) (n : ℕ)
    (pad : ∀ i<3,x i=0) :
    (∀ i<n,H (i+3)=true → x (i+3)+x (i+2)+x i=η (i+3)) ↔
    (∀ i<n+3,x i=bypass H x η i) := by
  constructor
  · intro e i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 | 1 | 2 => exact pad _ (by decide)
      | a+3 =>
        rw [bypass,← ih a (by omega) (by omega),← ih (a+2) (by omega) (by omega)]
        split
        next h => linarith [e a (by omega) h]
        rfl
  intro e i hi h
  rw [e _ (by omega),e (i+2) (by omega),e i (by omega),bypass,if_pos h]
  ring
end SqSign126
