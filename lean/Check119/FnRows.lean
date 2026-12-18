import Check119.FnWalk
namespace Fn119.Graph
open Finset Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {n : ℕ} (G : Graph V) (σ : Fin n ≃ V)

theorem hit (i : Fin n) : G.Hit σ i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have b : G.Bound σ i := by
      intro v m
      let s := univ.filter fun j : Fin n => j < i ∧ v ∈ G.seen σ (j.val+1)
      have ne : s.Nonempty := by
        by_cases l : i.val = 0
        · rw [l] at m
          exact False.elim (notMem_empty _ (G.seen_min σ (s:=∅) (k:=0) (by simp [Closed]) (by simp) m))
        let j : Fin n := ⟨i.val-1,by omega⟩
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,by change i.val-1 < i.val;omega,
          by rw [show j.val+1=i.val by unfold j;simp;omega];exact m⟩⟩
      let j := s.min' ne
      obtain ⟨l,e⟩ := (mem_filter.mp (min'_mem s ne)).2
      have h : v ∉ G.seen σ j.val := by
        intro a
        by_cases t : j.val = 0
        · rw [t] at a
          exact notMem_empty _ (G.seen_min σ (s:=∅) (k:=0) (by simp [Closed]) (by simp) a)
        let k : Fin n := ⟨j.val-1,by omega⟩
        have lt : k < j := by change j.val-1 < j.val;omega
        have u : k ∈ s := mem_filter.mpr ⟨mem_univ _,lt.trans l,by
          rw [show k.val+1=j.val by unfold k;simp;omega];exact a⟩
        exact lt.not_ge (min'_le s _ u)
      exact ⟨j,l,(ih j l).1 v (mem_sdiff.mpr ⟨e,h⟩)⟩
    exact G.walk σ i b ∅ (σ i) X (empty_subset _) (G.first σ _ (by omega)) (Or.inr rfl)
      (by simp) (by simp [weight]) (by intro x _;simp [ev]) (by simp)

def Chain (P R : Fin n → ℝ[X]) (j : Fin n → Fin n) (x : Fin n → ℂ) :=
  ∀ i, ev (P i) (x i) = ev (R i) (x (j i))

theorem rows :
    ∃ P R : Fin n → ℝ[X], ∃ j : Fin n → Fin n,
    (∀ i, (P i).Monic ∧ (P i).natDegree = G.cost σ i ∧
      (R i).natDegree ≤ univ.sup (G.cost σ) ∧ (j i < i ∨ R i = 0)) ∧
    ∀ x, G.TrueSol σ x → Chain P R j x := by
  choose P R j d b prev e using fun i => (G.hit σ i).2
  let u := fun i => (P i).leadingCoeff⁻¹
  have nz (i) : P i ≠ 0 := by
    intro h
    have z := d i
    rw [h,natDegree_zero] at z
    exact (G.cost_pos σ i).ne z
  have nu (i) : u i ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (nz i))
  refine ⟨fun i => C (u i) * P i, fun i => C (u i) * R i,j,fun i => ?_,?_⟩
  · refine ⟨?_,by rw [natDegree_C_mul (nu i),d],by rw [natDegree_C_mul (nu i)];exact b i,
      (prev i).imp_right (fun h => by simp [h])⟩
    rw [Monic,leadingCoeff_mul,leadingCoeff_C]
    exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr (nz i))
  · intro x hx i
    have z := e i x hx
    unfold ev at *
    rw [Polynomial.map_mul,Polynomial.map_mul,eval_mul,eval_mul,z,map_C,eval_C,eval_C]
end Fn119.Graph
#print axioms Fn119.Graph.hit
#print axioms Fn119.Graph.rows
