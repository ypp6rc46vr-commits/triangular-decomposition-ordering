import Check119.FnSeen
import Check119.FnOptLift
namespace FnOpt119
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {n : ℕ} (G : Fn119.Graph V) (σ : Fin n ≃ V)

def reach (v u : V) : Prop := ∃ k : ℕ, G.p^[k] v = u

omit [Fintype V] in
theorem reach_refl (v : V) : reach G v v := ⟨0,rfl⟩

omit [Fintype V] in
theorem reach_trans (x y z : V) (h : reach G x y) (k : reach G y z) : reach G x z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨j+i,by rw [Function.iterate_add_apply]⟩

theorem reach_iff (v u : V) :
    reach G v u ↔ ∀ s, G.Closed s → v ∈ s → u ∈ s := by
  constructor
  · rintro ⟨k,rfl⟩ s hs hv
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hs _ ih
  intro h
  let s := univ.filter (reach G v)
  have closed : G.Closed s := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,reach_trans G v x _ (mem_filter.mp hx).2 ⟨1,rfl⟩⟩
  exact (mem_filter.mp (h s closed (mem_filter.mpr ⟨mem_univ _,reach_refl G v⟩))).2

theorem mem_seen (k : ℕ) (u : V) :
    u ∈ G.seen σ k ↔ ∃ i : Fin n, i.val < k ∧ reach G (σ i) u := by
  constructor
  · let s := univ.filter fun u => ∃ i : Fin n, i.val < k ∧ reach G (σ i) u
    have closed : G.Closed s := by
      intro x hx
      obtain ⟨i,hi,r⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,i,hi,reach_trans G _ _ _ r ⟨1,rfl⟩⟩
    have h (i : Fin n) (hi : i.val < k) : σ i ∈ s :=
      mem_filter.mpr ⟨mem_univ _,i,hi,reach_refl _ _⟩
    intro hu
    exact (mem_filter.mp (G.seen_min σ closed h hu)).2
  rintro ⟨i,hi,r⟩
  exact (reach_iff G _ _).mp r _ (G.seen_closed σ k) (G.first σ i hi)

theorem rawBlock (i : Fin n) : G.block σ i = fresh (reach G) σ i := by
  ext u
  simp only [Fn119.Graph.block,mem_sdiff,mem_seen,fresh,cone,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨j,hj,r⟩,none⟩
    have e : j = i := Fin.ext (by
      by_contra ne
      exact none ⟨j,by omega,r⟩)
    exact ⟨e ▸ r,fun j lt r' => none ⟨j,lt,r'⟩⟩
  rintro ⟨r,h⟩
  exact ⟨⟨i,Nat.lt_succ_self _,r⟩,fun ⟨j,hj,rj⟩ => h j hj rj⟩

theorem rawCost (i : Fin n) :
    G.cost σ i = ∏ u ∈ fresh (reach G) σ i, G.q u := by
  rw [Fn119.Graph.cost,rawBlock,Fn119.Graph.weight]

theorem F3_graph [NeZero n] :
    let w := weight (piece (reach G)) G.q
    let top := univ.sup (fun v => ∏ u ∈ cone (reach G) v, G.q u)
    low n w ≤ ∑ i, G.cost σ i ∧ univ.sup w ≤ univ.sup (G.cost σ) ∧
    univ.sup (G.cost σ) ≤ top ∧
    ((∑ i, G.cost σ i) = low n w ↔ ∀ i, (block (piece (reach G)) σ i).card ≤ 1) ∧
    (∃ τ : Fin n ≃ V, (∑ i, G.cost τ i) = low n w ∧ univ.sup (G.cost τ) = univ.sup w) ∧
    ∃ τ : Fin n ≃ V, univ.sup (G.cost τ) = top := by
  have e (τ : Fin n ≃ V) : G.cost τ = (fun i => ∏ u ∈ fresh (reach G) τ i, G.q u) :=
    funext (rawCost G τ)
  simpa only [rawL,rawC,e] using F3 (reach G) σ G.q (reach_refl G) (reach_trans G) G.large

end FnOpt119
#print axioms FnOpt119.reach_refl
#print axioms FnOpt119.reach_trans
#print axioms FnOpt119.reach_iff
#print axioms FnOpt119.mem_seen
#print axioms FnOpt119.rawBlock
#print axioms FnOpt119.rawCost
#print axioms FnOpt119.F3_graph
