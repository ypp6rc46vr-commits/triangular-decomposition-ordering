import Check119.FnSeen
namespace Fn119.Graph
open Finset Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {n : ℕ} (G : Graph V) (σ : Fin n ≃ V)

noncomputable def ev (p : ℝ[X]) (z : ℂ) := (p.map (algebraMap ℝ ℂ)).eval z
def TrueSol (x : Fin n → ℂ) := ∀ v, ev (G.P v) (x (σ.symm v)) =
  if G.A v then (G.c v : ℂ) else x (σ.symm (G.p v))
def Represents (i : Fin n) (p : ℝ[X]) (v : V) :=
  ∀ x, G.TrueSol σ x → ev p (x i) = x (σ.symm v)

def Bound (i : Fin n) := ∀ v ∈ G.seen σ i.val,
  ∃ j < i, ∃ p : ℝ[X], p.natDegree < G.cost σ j ∧ G.Represents σ j p v

def Hit (i : Fin n) :=
  (∀ v ∈ G.block σ i, ∃ p : ℝ[X], p.natDegree < G.cost σ i ∧ G.Represents σ i p v) ∧
  ∃ P R : ℝ[X], ∃ j : Fin n, P.natDegree = G.cost σ i ∧ R.natDegree ≤ univ.sup (G.cost σ) ∧
    (j < i ∨ R = 0) ∧ ∀ x, G.TrueSol σ x → ev P (x i) = ev R (x j)

theorem walk (i : Fin n) (bound : G.Bound σ i) (s : Finset V) (v : V) (P : ℝ[X])
    (sub : s ⊆ G.block σ i) (reach : v ∈ G.seen σ (i.val+1))
    (init : σ i ∈ s ∨ σ i = v)
    (last : ∀ w ∈ s, G.p w ∈ s ∨ G.p w = v)
    (deg : P.natDegree = G.weight s) (repr : G.Represents σ i P v)
    (track : ∀ w ∈ s, ∃ Q : ℝ[X], Q.natDegree < G.weight s ∧ G.Represents σ i Q w) :
    G.Hit σ i := by
  by_cases old : v ∈ G.seen σ i.val
  · have e := G.complete σ i s sub (init.imp_right (fun (a : σ i = v) => a.symm ▸ old))
      (fun w hw => (last w hw).imp_right (fun (a : G.p w = v) => a.symm ▸ old))
    subst s
    obtain ⟨j,hj,Q,d,r⟩ := bound v old
    exact ⟨track,P,Q,j,deg,d.le.trans (le_sup (mem_univ _)),Or.inl hj,
      fun x hx => (repr x hx).trans (r x hx).symm⟩
  by_cases loop : v ∈ s
  · have e := G.complete σ i s sub (Or.inl (init.elim id (fun a => a.symm ▸ loop)))
      (fun w hw => Or.inl ((last w hw).elim id (fun a => a.symm ▸ loop)))
    obtain ⟨Q,d,r⟩ := track v loop
    subst s
    refine ⟨track,P-Q,0,i,(natDegree_sub_eq_left_of_natDegree_lt (d.trans_eq deg.symm)).trans deg,
      by simp,Or.inr rfl,fun x hx => ?_⟩
    simp [ev,Polynomial.map_sub]
    apply sub_eq_zero.mpr;simpa [ev] using (repr x hx).trans (r x hx).symm
  let t := insert v s
  have ts : t ⊆ G.block σ i := insert_subset (mem_sdiff.mpr ⟨reach,old⟩) sub
  have u : σ i ∈ t := init.elim (mem_insert_of_mem ·) (fun a => a.symm ▸ mem_insert_self _ _)
  have ed : G.weight t = G.q v * G.weight s := prod_insert loop
  have inc : G.weight s < G.weight t := by
    rw [ed]
    have h : 1 < G.q v := G.large v
    exact lt_mul_of_one_lt_left (prod_pos (fun w _ => G.qpos w)) h
  have tr (w) (hw : w ∈ t) : ∃ Q : ℝ[X], Q.natDegree < G.weight t ∧ G.Represents σ i Q w := by
    rcases mem_insert.mp hw with rfl|h
    · exact ⟨P,deg.trans_lt inc,repr⟩
    obtain ⟨Q,d,r⟩ := track w h
    exact ⟨Q,d.trans inc,r⟩
  have lt' (w) (hw : w ∈ t) : G.p w ∈ t ∨ G.p w = G.p v := by
    rcases mem_insert.mp hw with rfl|h
    · exact Or.inr rfl
    exact Or.inl (mem_insert.mpr (last w h).symm)
  let Z := (G.P v).comp P
  have zd : Z.natDegree = G.weight t := by rw [ed,←deg];exact natDegree_comp
  have ze (x) (hx : G.TrueSol σ x) : ev Z (x i) =
      if G.A v then (G.c v:ℂ) else x (σ.symm (G.p v)) := by
    unfold Z ev
    rw [map_comp,eval_comp]
    exact (congrArg (fun y => ev (G.P v) y) (repr x hx)).trans (hx v)
  by_cases a : G.A v
  · have e := G.complete σ i t ts (Or.inl u) (fun w hw => Or.inl
      ((lt' w hw).elim id (fun h => by rw [h,G.anchor v a];exact mem_insert_self _ _)))
    refine ⟨?_,Z-C (G.c v),0,i,?_,by simp,Or.inr rfl,?_⟩
    · unfold cost;rw [←e];exact tr
    · rw [natDegree_sub_C,zd,e];rfl
    · intro x hx
      have h := ze x hx
      rw [if_pos a] at h
      simp [ev,Polynomial.map_sub] at h ⊢
      exact sub_eq_zero.mpr h
  exact walk i bound t (G.p v) Z ts (G.seen_closed σ _ v reach) (Or.inl u) lt' zd
    (fun x hx => by rw [ze x hx,if_neg a]) tr
termination_by Fintype.card V - s.card
decreasing_by
  have ht : t.card = s.card+1 := card_insert_of_notMem loop
  have := card_le_univ t
  exact (show ∀ m k N : ℕ,m=k+1 → m ≤ N → N-m < N-k from by intros;omega) _ _ _ ht this
end Fn119.Graph
#print axioms Fn119.Graph.walk
