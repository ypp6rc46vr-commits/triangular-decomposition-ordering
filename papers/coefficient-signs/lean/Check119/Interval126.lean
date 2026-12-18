import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Interval126
open Finset

-- Three boundary slots precede position 0. The anchor x_n is supplied separately.
def run (B : ℕ → ℚ) (z : ℕ → ℚ) : ℕ → ℚ
  | 0 => B 0
  | 1 => B 1
  | 2 => B 2
  | j+3 => z j-run B z (j+2)-run B z j

def state (x : ℕ → ℚ) (a : ℕ) (j : ℕ) := x (a+j)

theorem solve (B z : ℕ → ℚ) (a i : ℕ) :
    run B z (a+i) = run (state (run B z) a) (state z a) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 | 1 | 2 => rfl
    | j+3 =>
      change run B z (a+j+3)=_
      rw [run,run,Nat.add_assoc a j 2,ih (j+2) (by omega),ih j (by omega)]
      rfl

theorem linear (B z : ℕ → ℚ) (j : ℕ) : run B z j=run B 0 j+run 0 z j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 | 2 => simp [run]
    | i+3 =>
      simp only [run,Pi.zero_apply]
      rw [ih (i+2) (by omega),ih i (by omega)]
      ring

theorem initial (B B' z z' : ℕ → ℚ) (s : ℕ) (a : ∀ k<3,B k=B' k)
    (b : ∀ k<s,z k=z' k) (j : ℕ) (h : j<s+3) : run B z j=run B' z' j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 | 2 => simp [run,a]
    | i+3 =>
      rw [run,run,b i (by omega),ih (i+2) (by omega) (by omega),ih i (by omega) (by omega)]

def splice (z w : ℕ → ℚ) (a s i : ℕ) :=
  if a≤i ∧ i<a+s then w (i-a) else z i

theorem change (B z w : ℕ → ℚ) (a s : ℕ) (j : ℕ) (h : j<s+3) :
    run B (splice z w a s) (a+j) = run (state (run B z) a) 0 j + run 0 w j := by
  rw [solve,← linear]
  apply initial _ _ _ _ s _ _ _ h
  · intro k hk
    exact initial _ _ _ _ a (fun _ _ => rfl)
      (fun i hi => by simp [splice,hi.not_ge]) (a+k) (by omega)
  intro k hk
  simp [state,splice,hk]

theorem follows (B z w : ℕ → ℚ) (a s : ℕ)
    (eq : ∀ j<3,run 0 w (s+j)=run 0 (state z a) (s+j)) (r : ℕ) :
    run B (splice z w a s) (a+s+r)=run B z (a+s+r) := by
  rw [solve B _ (a+s),solve B z (a+s)]
  apply initial _ _ _ _ (r+1) _ _ _ (by omega)
  · intro j hj
    unfold state
    rw [Nat.add_assoc,change B z w a s (s+j) (by omega),eq j hj,← linear,← solve]
  intro i _
  unfold state splice
  rw [if_neg (by omega)]

theorem compatible (B z w : ℕ → ℚ) (a s : ℕ) (U : Finset ℕ)
    (ok : ∀ j∈U,j<s ∧ run 0 w (j+3)=run 0 (state z a) (j+3)) :
    ∀ j∈U,run B (splice z w a s) (a+(j+3))=run B z (a+(j+3)) := by
  intro j hj
  obtain ⟨h,e⟩ := ok j hj
  rw [change B z w a s _ (by omega),e,← linear,← solve]

theorem legal (b : ℚ) (z w : ℕ → ℚ) (hz : ∀ i,z i=0 ∨ z i=b)
    (hw : ∀ i,w i=0 ∨ w i=b) (a s : ℕ) :
    ∀ i,splice z w a s i=0 ∨ splice z w a s i=b := by
  intro i;unfold splice;split
  · exact hw _
  exact hz _
end Interval126
