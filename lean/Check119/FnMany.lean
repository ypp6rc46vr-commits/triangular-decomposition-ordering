import Check119.FnBand
namespace Fn119
open Polynomial Finset
open Set (Icc Ioo Ioo_subset_Icc_self)
structure Graph (V : Type) where
  p : V → V
  A : V → Bool
  anchor : ∀ v, A v → p v = v
  c : V → ℝ
  P : V → ℝ[X]
  large : ∀ v, 2 ≤ (P v).natDegree
namespace Graph
variable {V : Type} (G : Graph V)
noncomputable def q (v : V) := (G.P v).natDegree
def Sol (x : V → ℝ) := ∀ v, (G.P v).eval (x v) = if G.A v then G.c v else x (G.p v)
noncomputable def target (a b : V → ℝ) (v : V) (x : ℝ) :=
  if G.A v then G.c v else max (a (G.p v)) (min x (b (G.p v)))

structure Cert where
  a : V → ℝ
  b : V → ℝ
  pos : ∀ v, 0 < a v
  B : ∀ v, Band (G.P v) (G.target a b v) (a v) (b v)

theorem qpos (v) : 0 < G.q v := lt_of_lt_of_le (by decide : 0 < 2) (G.large v)

variable [Fintype V]
theorem many (H : G.Cert) :
    ∃ S : Finset (V → ℝ), S.card = ∏ v,G.q v ∧
      ∀ x ∈ S, G.Sol x ∧ ∀ v, 0 < x v := by
  classical
  choose g hg using fun v => (H.B v).inverse
  let D := (v : V) → Fin (G.q v)
  have pts (d : D) : ∃ x : V → ℝ, ∀ v, x v ∈ Ioo ((H.B v).lo (d v)) ((H.B v).hi (d v)) ∧
      (G.P v).eval (x v) = G.target H.a H.b v (x (G.p v)) := by
    obtain ⟨x,e⟩ := fixed Finset.univ G.p (fun v => g v (d v)) (fun v => (hg v _).1)
      (fun v => ⟨_,_,fun y => Ioo_subset_Icc_self ((hg v (d v)).2 y).1⟩)
    refine ⟨x,fun v => ?_⟩
    have h := (hg v (d v)).2 (x (G.p v))
    rw [←e v (mem_univ _)] at h
    exact h
  choose f hf using pts
  have inj : Function.Injective f := by
    intro d e h
    funext v
    apply (H.B v).unique_index (hf d v).1
    rw [h]
    exact (hf e v).1
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ]
    simp [D,Fintype.card_pi]
  intro x hx
  obtain ⟨d,_,rfl⟩ := mem_image.mp hx
  have l (v) : f d v ∈ Icc (H.a v) (H.b v) := by
    have t := (H.B v).valid (d v)
    have e := (hf d v).1
    exact ⟨t.1.trans e.1.le,e.2.le.trans t.2.2⟩
  refine ⟨fun v => ?_,fun v => (H.pos v).trans_le (l v).1⟩
  rw [(hf d v).2,target,min_eq_left (l _).2,max_eq_right (l _).1]
end Graph
end Fn119
#print axioms Fn119.Graph.many
