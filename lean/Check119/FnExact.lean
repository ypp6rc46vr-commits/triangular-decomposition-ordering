import Check119.FnSat
import Check119.FnRows
namespace Fn119.Graph
open Finset Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {n : ℕ} (G : Graph V) (σ : Fin n ≃ V)

theorem F2 [NeZero n] (H : G.Cert) :
    ∃ S : Finset (Fin n → ℂ), ∃ P R : Fin n → ℝ[X], ∃ j : Fin n → Fin n,
    (∀ i, (P i).Monic ∧ (P i).natDegree = G.cost σ i ∧
      (R i).natDegree ≤ univ.sup (G.cost σ) ∧ (j i < i ∨ R i = 0)) ∧
    (∀ x, (x ∈ S ↔ G.TrueSol σ x) ∧ (x ∈ S ↔ Chain P R j x)) ∧
    S.card = (∏ v, G.q v) ∧ (∀ x ∈ S, ∀ i, ∃ z : ℝ, 0 < z ∧ (z:ℂ) = x i) ∧
    ∀ i, ∀ y ∈ S, ((S.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i)).card =
      G.cost σ i := by
  obtain ⟨A,m,a⟩ := G.many H
  obtain ⟨P,R,j,d,e⟩ := G.rows σ
  let f : (V → ℝ) → Fin n → ℂ := fun y i => (y (σ i) : ℂ)
  have inj : Function.Injective f := by
    intro y z eq
    funext v
    obtain ⟨i,rfl⟩ := σ.surjective v
    exact Complex.ofReal_injective (congrFun eq i)
  let S := A.image f
  have size : S.card = ∏ v, G.q v := by unfold S;rw [card_image_of_injective _ inj,m]
  have sub (x) (hx : x ∈ S) : G.TrueSol σ x ∧ (∀ i, ∃ z : ℝ, 0 < z ∧ (z:ℂ) = x i) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨sol,pos⟩ := a y hy
    refine ⟨fun v => ?_,fun i => ⟨_,pos (σ i),rfl⟩⟩
    simp only [ev,f,σ.apply_symm_apply,eval_map]
    change eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (y v)) _ = _
    rw [eval₂_at_apply,sol v,apply_ite (algebraMap ℝ ℂ)]
    rfl
  have lo : ∏ i,G.cost σ i ≤ S.card := by rw [size,prod_cost]
  let T := {x | Chain P R j x}
  have cap (i) (y : Fin n → ℂ) : ∃ r : Finset ℂ, r.card ≤ G.cost σ i ∧
      ∀ x ∈ T, (∀ k, k < i → x k = y k) → x i ∈ r := by
    let B := (P i).map (algebraMap ℝ ℂ) - C (ev (R i) (y (j i)))
    have deg : B.natDegree = G.cost σ i := by
      unfold B;rw [natDegree_sub_C,(d i).1.natDegree_map,(d i).2.1]
    have nz : B ≠ 0 := fun h => (G.cost_pos σ i).ne (by rw [←deg,h,natDegree_zero])
    refine ⟨B.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg.le),?_⟩
    intro x hx pr
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    unfold B
    rw [eval_sub,eval_C,sub_eq_zero]
    apply (hx i).trans
    rcases (d i).2.2.2 with l|l
    · rw [pr _ l]
    · simp [l,ev]
  obtain ⟨eq,_,fib⟩ := Fn119.saturated S T _ (G.cost_pos σ) lo
    (fun x hx => e x (sub x hx).1) cap
  have equal (x) : x ∈ S ↔ Chain P R j x := Set.ext_iff.mp eq x
  exact ⟨S,P,R,j,d,fun x => ⟨⟨fun hx => (sub x hx).1,fun h => (equal x).mpr (e x h)⟩,equal x⟩,
    size,fun x hx => (sub x hx).2,fib⟩
end Fn119.Graph
#print axioms Fn119.Graph.F2
