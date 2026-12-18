import Check119.FnExact
import Check119.FnLower
import Mathlib.RingTheory.MvPolynomial.Basic
namespace Fn119
open Polynomial Finset
open scoped Classical
variable {n : ℕ} {B : Type} [Fintype B]

abbrev Main (i : Fin n) := Polynomial (MvPolynomial {j : Fin n // j < i} ℂ)

noncomputable def spec {i : Fin n} (p : Main i) (x : Fin n → ℂ) :=
  p.map (MvPolynomial.eval (fun j => x j.val))

noncomputable def tot {i : Fin n} (p : Main i) :=
  p.support.sup (fun e => e + (p.coeff e).totalDegree)

noncomputable def terms {i : Fin n} (p : Main i) :=
  ∑ e ∈ p.support, (p.coeff e).support.card

theorem spec_le {i : Fin n} (p : Main i) (x : Fin n → ℂ) :
    (spec p x).natDegree ≤ p.natDegree ∧ (spec p x).natDegree ≤ tot p ∧
    (spec p x).support.card ≤ terms p := by
  refine ⟨natDegree_map_le,natDegree_map_le.trans ?_,(card_le_card (support_map_subset _ p)).trans ?_⟩
  · by_cases h : p = 0
    · simp [h]
    exact (Nat.le_add_right _ _).trans (le_sup
      (f:=fun e => e + (p.coeff e).totalDegree) (natDegree_mem_support_of_nonzero h))
  · unfold terms
    exact (card_eq_sum_ones _).trans_le (sum_le_sum (fun e he =>
      card_pos.mpr (MvPolynomial.support_nonempty.mpr (mem_support_iff.mp he))))

def Legal (T : Set (Fin n → ℂ)) (p : B → (i : Fin n) → Main i) :=
  ∀ x ∈ T, ∃ b, ∀ i, spec (p b i) x ≠ 0 ∧ (spec (p b i) x).eval (x i) = 0

omit [Fintype B] in
theorem records (S : Finset (Fin n → ℂ)) (p : B → (i : Fin n) → Main i)
    (h : Legal S p) : F2records S (fun b i => (p b i).natDegree)
      (fun b i => tot (p b i)) (fun b i => terms (p b i)) := by
  refine ⟨fun b x => ∀ i, spec (p b i) x ≠ 0 ∧ (spec (p b i) x).eval (x i) = 0,h,
    fun b i y => ⟨spec (p b i) y,fun x _ u a => ?_⟩⟩
  have e : spec (p b i) y = spec (p b i) x := by
    have t : (fun j : {j : Fin n // j < i} => y j.val) = fun j => x j.val :=
      funext (fun j => (a _ j.property).symm)
    rw [spec,t];rfl
  rw [e]
  obtain ⟨l,m,r⟩ := spec_le (p b i) x
  exact ⟨(u i).1,l,m,r,(u i).2⟩

theorem concrete {V : Type} [Fintype V] [NeZero n] (G : Graph V) (σ : Fin n ≃ V)
    (H : G.Cert) (p : B → (i : Fin n) → Main i) (h : Legal {x | G.TrueSol σ x} p) :
    F2budget (G.cost σ) (fun b i => (p b i).natDegree) ∧
    F2budget (G.cost σ) (fun b i => tot (p b i)) ∧
    F2budget (G.cost σ) (fun b i => terms (p b i)-1) ∧
    n + ∑ i, G.cost σ i ≤ ∑ b, ∑ i, terms (p b i) := by
  obtain ⟨S,_,_,_,_,eq,m,pos,fib⟩ := G.F2 σ H
  have ne : S.Nonempty := card_pos.mp (m.symm ▸ (show 0 < ∏ v, G.q v from prod_pos (fun v _ => G.qpos v)))
  have r := records S p (fun x hx => h x ((eq x).1.mp hx))
  obtain ⟨a,b,c,_,d⟩ := F2lower S ne _ pos fib _ _ _ r
  exact ⟨a,b,c,d⟩
end Fn119
#print axioms Fn119.concrete
