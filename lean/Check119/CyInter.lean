import Check119.CyCover
import Check119.CySparse
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Separable
namespace Cycle119
open Polynomial Finset
variable {n : ℕ} [NeZero n]

theorem interpolate_group (s : Finset (Point n)) (ne : s.Nonempty) (j : Fin n) :
    ∃ p : Polynomial ℚ, ∃ h : Fin n → Polynomial ℚ,
      p.Monic ∧ p.Separable ∧ p.natDegree = s.card ∧ p.support.card = s.card+1 ∧
      (∀ i, (h i).degree < ↑s.card) ∧
      ∀ y : Fin n → ℂ, ((p.map (algebraMap ℚ ℂ)).eval (y j) = 0 ∧
        ∀ i, i ≠ j → y i = ((h i).map (algebraMap ℚ ℂ)).eval (y j)) ↔
          ∃ x ∈ s, x.val = y := by
  classical
  let p := ∏ x ∈ s, (X - C (coord j x))
  let h := fun i => Lagrange.interpolate s (coord j) (coord i)
  have mon : p.Monic := monic_prod_of_monic s _ fun x _ => monic_X_sub_C _
  have deg : p.natDegree = s.card := natDegree_finset_prod_X_sub_C_eq_card s (coord j)
  have roots (z : ℂ) : (p.map (algebraMap ℚ ℂ)).eval z = 0 ↔ ∃ x ∈ s, z = x.val j := by
    simp only [p,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,eval_prod,
      eval_sub,eval_X,eval_C,prod_eq_zero_iff,sub_eq_zero]
    change (∃ x ∈ s, z = (coord j x : ℂ)) ↔ _
    simp_rw [coord_cast]
  have node (x : Point n) (hx : x ∈ s) (i : Fin n) :
      ((h i).map (algebraMap ℚ ℂ)).eval (x.val j) = x.val i := by
    rw [←coord_cast j x,←coord_cast i x,eval_map]
    change eval₂ (algebraMap ℚ ℂ) ((algebraMap ℚ ℂ) (coord j x)) (h i) = _
    rw [eval₂_at_apply]
    exact congrArg (algebraMap ℚ ℂ)
      (Lagrange.eval_interpolate_at_node (coord i) (coord_inj j).injOn hx)
  refine ⟨p,h,mon,separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ e => coord_inj j e),
    deg,?_,fun i => Lagrange.degree_interpolate_lt (coord i) (coord_inj j).injOn,?_⟩
  · have nz : p ≠ 0 := fun e => (card_pos.mpr ne).ne' (by rw [←deg,e,natDegree_zero])
    have low := (single sparse s j (p.map (algebraMap ℚ ℂ)) (map_ne_zero nz)
      (fun x hx => (roots _).mpr ⟨x,hx,rfl⟩)).1
    have high := terms_le p
    have middle := card_le_card (support_map_subset (algebraMap ℚ ℂ) p)
    omega
  intro y
  constructor
  · rintro ⟨r,v⟩
    obtain ⟨x,hx,e⟩ := (roots _).mp r
    refine ⟨x,hx,funext fun i => ?_⟩
    by_cases hij : i = j
    · rw [hij,e]
    rw [v i hij,e,node x hx]
  rintro ⟨x,hx,rfl⟩
  exact ⟨(roots _).mpr ⟨x,hx,rfl⟩,fun i _ => (node x hx i).symm⟩
end Cycle119
#print axioms Cycle119.interpolate_group
