import Check119.PathPoly
namespace Path119
open Finset Polynomial
variable {n : ℕ} (τ : Equiv.Perm (Fin n))

theorem prev (k : ℕ) : depth τ k = 0 ∨
    ∃ j : Fin n, j.val < k ∧ depth τ k = (τ j).val + 1 := by
  by_cases t : (univ.filter fun i : Fin n => i.val < k).Nonempty
  · obtain ⟨i,hi,e⟩ := sup_mem_of_nonempty (f:=fun i => (τ i).val+1) t
    exact Or.inr ⟨i,(mem_filter.mp hi).2,e.symm⟩
  · left;simp [depth,not_nonempty_iff_eq_empty.mp t]

noncomputable def row (i : Fin n) := eqn (depth τ i.val) ((τ i).val+1)
def Meets (y : ℕ → ℂ) := y 0 = 1 ∧ ∀ i : Fin n,
  (specialize (row τ i) (y (depth τ i.val))).eval (y ((τ i).val+1)) = 0

theorem extendible (y : ℕ → ℂ) (h : Meets τ y) (k : ℕ) (hk : k ≤ n) :
    ∃ a : Fin (2^n), ∀ i : Fin n, i.val < k → y ((τ i).val+1) = (value a.val ((τ i).val+1) : ℂ) := by
  induction k with
  | zero => exact ⟨⟨0,by positivity⟩,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    let i : Fin n := ⟨k,hk⟩
    have w : y (depth τ i.val) = (value a.val (depth τ i.val):ℂ) := by
      rcases prev τ i.val with e|⟨j,hj,e⟩
      · simp [e,h.1,value,grid,Nat.mod_one]
      · rw [e];exact ha j hj
    have z := h.2 i
    rw [row,w,roots_iff] at z
    obtain ⟨b,hb,e⟩ := z
    obtain ⟨c,hc,rfl⟩ := ((P1 τ i a).2.2 b).mp hb
    refine ⟨c,fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with t|t
    · rw [ha j t,hc j t]
    · rwa [show j=i from Fin.ext t]

theorem exact_chain (y : ℕ → ℂ) : Meets τ y ↔ Solves n y := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := extendible τ y h n le_rfl
    have e (j : ℕ) (hj : j ≤ n) : y j = (value a.val j:ℂ) := by
      cases j with
      | zero => simp [h.1,value,grid,Nat.mod_one]
      | succ j =>
        obtain ⟨i,hi⟩ := τ.surjective ⟨j,hj⟩
        simpa only [hi] using ha i i.isLt
    refine ⟨h.1,fun i hi => ?_⟩
    rw [e i hi.le,e (i+1) hi]
    exact (valid a.val n).2 i hi
  · intro h
    obtain ⟨a,ha,_⟩ := solve n y h
    refine ⟨h.1,fun i => ?_⟩
    rw [row,ha _ (depth_le τ _),ha _ (τ i).isLt,roots_iff]
    exact ⟨_,fiber_mem rfl,rfl⟩

theorem row_cost (i : Fin n) :
    (row τ i).Monic ∧ (row τ i).natDegree = 2^(jump τ i) ∧
    (row τ i).support.card = 2^(jump τ i)+1 ∧
    ∀ a, (specialize (row τ i) (value a (depth τ i.val))).Separable := by
  rw [jump,depth_succ,show ∀ u v : ℕ,max u v-u=v-u by omega]
  exact poly _ _

theorem cost_exact [NeZero n] :
    (∑ i,(row τ i).natDegree) = L τ ∧ univ.sup (fun i => (row τ i).natDegree) = C τ ∧
    (∑ i,(row τ i).support.card) = n + L τ := by
  simp only [(row_cost τ _).2.1,(row_cost τ _).2.2.1,L,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,add_comm _ n,true_and,and_true]
  obtain ⟨i,hi,e⟩ := sup_mem_of_nonempty (f:=jump τ) univ_nonempty
  refine le_antisymm (Finset.sup_le (fun j _ => Nat.pow_le_pow_right (by decide) (jump_le_height τ j))) ?_
  rw [C,height,←e]
  exact le_sup (f:=fun i => 2^jump τ i) hi
end Path119
#print axioms Path119.prev
#print axioms Path119.exact_chain
#print axioms Path119.row_cost
#print axioms Path119.cost_exact
