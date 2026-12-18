import Check119.PathCost
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Separable
namespace Path119
open Finset Polynomial
noncomputable section
def coeffAt (u v c : ℕ) : Polynomial ℚ :=
  Lagrange.interpolate (range (2^u)) (grid u) (fun a => root u v a c)

def eqn (u v : ℕ) : Polynomial (Polynomial ℚ) :=
  ∏ c ∈ range (2^(v-u)), (X - Polynomial.C (coeffAt u v c))

def specialize (p : Polynomial (Polynomial ℚ)) (z : ℂ) :=
  p.map (eval₂RingHom (algebraMap ℚ ℂ) z)

theorem node (u v a c : ℕ) :
    eval₂RingHom (algebraMap ℚ ℂ) (value a u:ℂ) (coeffAt u v c) = (root u v a c:ℂ) := by
  change eval₂ (algebraMap ℚ ℂ) ((algebraMap ℚ ℂ) (grid u (a%2^u))) _ = _
  rw [eval₂_at_apply,coeffAt,Lagrange.eval_interpolate_at_node _ (grid_inj u).injOn
    (mem_range.mpr (Nat.mod_lt a (by positivity)))]
  simp only [root,digit,Nat.mod_mod]
  rfl

theorem specialized (u v a : ℕ) :
    specialize (eqn u v) (value a u) =
      ∏ c ∈ range (2^(v-u)), (X - Polynomial.C (root u v a c:ℂ)) := by
  simp only [specialize,eqn,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,node]

theorem roots_iff (u v a : ℕ) (z : ℂ) :
    (specialize (eqn u v) (value a u)).eval z = 0 ↔ ∃ b ∈ fiber u v a, z = (b:ℂ) := by
  simp [specialized,eval_prod,prod_eq_zero_iff,sub_eq_zero,fiber]

theorem poly (u v : ℕ) :
    (eqn u v).Monic ∧ (eqn u v).natDegree = 2^(v-u) ∧
    (eqn u v).support.card = 2^(v-u)+1 ∧ ∀ a,
      (specialize (eqn u v) (value a u)).Separable := by
  have m : (eqn u v).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have d : (eqn u v).natDegree = 2^(v-u) := by
    rw [eqn,natDegree_finset_prod_X_sub_C_eq_card,card_range]
  refine ⟨m,d,?_,fun a => ?_⟩
  · have l := Cycle119.sparse (specialize (eqn u v) (value 0 u)) (m.map _).ne_zero
      (fiber u v 0) (by
        intro z hz
        obtain ⟨c,_,rfl⟩ := mem_image.mp hz
        exact grid_pos _ _) (fun z hz => (roots_iff _ _ _ _).mpr ⟨z,hz,rfl⟩)
    have b := card_le_card (support_map_subset (eval₂RingHom (algebraMap ℚ ℂ) (value 0 u)) (eqn u v))
    rw [fiber_size] at l
    unfold specialize at l
    have q := Cycle119.terms_le (eqn u v)
    have p : 0 < (2:ℕ)^(v-u) := by positivity
    omega
  · rw [specialized]
    apply separable_prod_X_sub_C_iff'.mpr
    intro i hi j hj e
    have m := fiber_size u v a
    exact (card_image_iff.mp (m.trans (card_range _).symm)) hi hj (Rat.cast_injective e)
end
end Path119
#print axioms Path119.roots_iff
#print axioms Path119.poly
