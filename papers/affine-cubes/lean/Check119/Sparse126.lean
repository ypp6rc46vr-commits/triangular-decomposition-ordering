import Check119.Affine122
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace Sparse126
theorem productInverse {V : Type} [AddCommGroup V] (M P : V →+ V)
    (pinv : ∀ x,P (M x)=x) (x y : V) :
    let U := M x+y
    let V' := x+(M y+P y)
    (P U+P (P (P U))-P (P V')=x) ∧ (P V'-P (P U)=y) := by
  intro U V'
  have h := Affine122.inverse M P pinv x y
  dsimp only at h
  rw [add_comm (P y) (M y),map_sub,map_sub,map_sub] at h
  constructor
  · dsimp [U,V']
    rw [add_comm (P (M x+y)),add_sub_assoc,← sub_neg_eq_add]
    simpa only [sub_eq_add_neg,neg_add_rev,neg_neg,add_comm,add_left_comm,add_assoc] using h.2
  exact h.1

theorem evenStep (a b d : ℤ) (ha : a≠b) (hd : -1≤d ∧ d≤1) :
    2*(2*a-2*b)+2*d ≠ 0 := by omega

theorem gate (x y z : Fin 3) :
    (∃ p q : Fin 3,p≠x ∧ q≠y ∧ p≠q ∧ p≠z ∧ q≠z) ↔ (x=y → z=x) := by
  revert x y z
  decide

theorem boost : (11/12:ℚ)^9<1/2 := by norm_num
end Sparse126
