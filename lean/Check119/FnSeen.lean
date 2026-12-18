import Check119.FnMany
namespace Fn119.Graph
open Finset Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {n : ℕ} (G : Graph V) (σ : Fin n ≃ V)
def Closed (s : Finset V) := ∀ v ∈ s, G.p v ∈ s

noncomputable def seen (k : ℕ) : Finset V :=
  univ.filter fun v => ∀ s, G.Closed s → (∀ i : Fin n,i.val < k → σ i ∈ s) → v ∈ s
noncomputable def block (i : Fin n) := G.seen σ (i.val+1) \ G.seen σ i.val
noncomputable def weight (s : Finset V) := ∏ v ∈ s, G.q v
noncomputable def cost (i : Fin n) := G.weight (G.block σ i)

theorem seen_min {k} {s : Finset V} (cs : G.Closed s) (h : ∀ i : Fin n, i.val < k → σ i ∈ s) :
    G.seen σ k ⊆ s := fun _ m => (mem_filter.mp m).2 s cs h

theorem seen_closed (k) : G.Closed (G.seen σ k) := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,fun s cs h => cs v ((mem_filter.mp hv).2 s cs h)⟩
theorem first (i : Fin n) {k} (hi : i.val < k) : σ i ∈ G.seen σ k :=
  mem_filter.mpr ⟨mem_univ _,fun _ _ h => h i hi⟩
theorem mono : Monotone (G.seen σ) := fun _ _ h =>
  G.seen_min σ (G.seen_closed σ _) (fun i l => G.first σ i (l.trans_le h))
theorem cost_pos (i) : 0 < G.cost σ i := prod_pos (fun v _ => G.qpos v)
theorem complete (i : Fin n) (s : Finset V) (sub : s ⊆ G.block σ i)
    (init : σ i ∈ s ∨ σ i ∈ G.seen σ i.val)
    (h : ∀ v ∈ s, G.p v ∈ s ∨ G.p v ∈ G.seen σ i.val) :
    s = G.block σ i := by
  let t := s ∪ G.seen σ i.val
  have ct : G.Closed t := by
    intro v m
    rcases mem_union.mp m with l|l
    · exact mem_union.mpr (h v l)
    exact mem_union_right _ (G.seen_closed σ _ v l)
  have u : G.seen σ (i.val+1) ⊆ t := by
    apply G.seen_min σ ct
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|e
    · exact mem_union_right _ (G.first σ _ e)
    rw [Fin.ext e]
    exact mem_union.mpr init
  exact Subset.antisymm sub (fun v hv => (mem_union.mp (u (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2)

theorem prod_cost : (∏ i, G.cost σ i) = ∏ v,G.q v := by
  have ini : G.seen σ 0 = ∅ := eq_empty_of_forall_notMem (by
    intro x hx
    have a := G.seen_min σ (s:=∅) (k:=0) (by simp [Closed]) (by simp) hx
    exact notMem_empty _ a)
  have fin : G.seen σ n = univ := eq_univ_of_forall (fun v => by
    obtain ⟨i,rfl⟩ := σ.surjective v
    exact G.first σ _ i.isLt)
  have acc (k : ℕ) (l : k ≤ n) :
      ∏ i ∈ (univ.filter fun i : Fin n => i.val < k), G.cost σ i = G.weight (G.seen σ k) := by
    induction k with
    | zero => simp [weight,ini]
    | succ k ih =>
      let i : Fin n := ⟨k,l⟩
      have eq : (univ.filter fun j : Fin n => j.val < k+1) =
          insert i (univ.filter fun j : Fin n => j.val < k) := by
        ext j;simp [Fin.ext_iff,i];omega
      rw [eq,prod_insert (by simp [i]),ih (by omega)]
      exact prod_sdiff (G.mono σ (Nat.le_succ k))
  simpa [weight,fin] using acc n le_rfl
end Fn119.Graph
#print axioms Fn119.Graph.prod_cost
