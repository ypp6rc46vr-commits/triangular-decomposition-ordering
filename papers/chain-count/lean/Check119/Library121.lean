import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Library121
open Finset

def mid (n : ℕ) := n.choose (n/2)

theorem step (n : ℕ) : 2*((n+1)*mid n) ≤ (n+2)*mid (n+1) := by
  let r := n/2
  have a := Nat.succ_mul_choose_eq n r
  have b := Nat.choose_mul_succ_eq n r
  have c := Nat.mul_le_mul_right (r+1) (Nat.choose_le_middle (r+1) (n+1))
  have d := Nat.mul_le_mul_right (n+1-r) (Nat.choose_le_middle r (n+1))
  change 2*((n+1)*n.choose r) ≤ _
  unfold mid
  conv_rhs => rw [show n+2 = (r+1)+(n+1-r) by unfold r; omega, Nat.add_mul]
  exact (show 2*((n+1)*n.choose r) =
    (n+1).choose (r+1)*(r+1) + (n+1).choose r*(n+1-r) by
      rw [← a,← b, Nat.succ_eq_add_one]; ring).le.trans (by simpa only [Nat.mul_comm] using Nat.add_le_add c d)

theorem scale (n k : ℕ) :
    2^k*((n+1)*mid n) ≤ (n+k+1)*mid (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (step (n+k))

theorem shift (n k : ℕ) (hk : k ≤ n) :
    2^k*mid (n-k) ≤ 2*2^(k-n/2)*mid n := by
  have sq (r : ℕ) : r+1 ≤ 2^r := by
    induction r with
    | zero => decide
    | succ r h => rw [pow_succ]; omega
  have e : n+1 ≤ (n-k+1)*(2*2^(k-n/2)) := by
    have g := Nat.mul_le_mul_left (n-k+1) (Nat.mul_le_mul_left 2 (sq (k-n/2)))
    apply le_trans _ g
    have t : 0 ≤ (n-k)*(k-n/2) := Nat.zero_le _
    nlinarith [show n+1 ≤ 2*(n-k)+2*(k-n/2)+2 by omega]
  have p := scale (n-k) k
  rw [Nat.sub_add_cancel hk] at p
  apply Nat.le_of_mul_le_mul_left _ (show 0<n-k+1 by omega)
  exact (show (n-k+1)*(2^k*mid (n-k)) = 2^k*((n-k+1)*mid (n-k)) by ring).le.trans
    (p.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ e))

theorem geom (q k t : ℕ) :
    ∑ j ∈ range (t+1), q.choose j * 2^(j+k) ≤ 2^k*mid q*2^(t+1) := by
  induction t with
  | zero =>
    rw [sum_range_one,zero_add]
    have b : q.choose 0 ≤ mid q := Nat.choose_le_middle 0 q
    rw [mul_comm (q.choose 0)]; exact (Nat.mul_le_mul_left (2^k) b).trans (Nat.le_mul_of_pos_right _ (by decide))
  | succ t ih =>
    rw [sum_range_succ, pow_add 2 (t+1) k, pow_succ _ (t+1)]
    have b : q.choose (t+1) ≤ mid q := Nat.choose_le_middle _ _
    exact (Nat.add_le_add ih (Nat.mul_le_mul_right _ b)).trans (le_of_eq (by ring))

theorem perBranch (n k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ range (n-max (n/2) k + 1), (n-k).choose j * 2^(j+k)
       ≤ 4*mid n*2^(n-n/2) := by
  apply (geom _ _ _).trans
  apply (Nat.mul_le_mul_right _ (shift n k hk)).trans
  rw [pow_succ]
  have eq : 2^(k-n/2)*2^(n-max (n/2) k)= (2:ℕ)^(n-n/2) := by
    rw [← pow_add]; congr 1; omega
  rw [← eq]
  exact le_of_eq (by ring)

theorem lower (n L : ℕ) (sz : mid n * 2^n ≤ L*(4*mid n*2^(n-n/2))) :
    2^(n/2) ≤ 4*L := by
  have pos : 0<mid n * 2^(n-n/2) := Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.div_le_self n 2)]
  exact sz.trans (le_of_eq (by ring))

theorem tilt (δ : ℝ) (h : 1/3≤δ) (g : δ≤1/2) :
    let p := 2*δ/(1+δ)
    1/2 ≤ p ∧ p ≤ 1-p/2 ∧ 2*p/(1-p/2)=4*δ ∧ 2*(1-p)/(1-p/2)=2*(1-δ) := by
  have e : 0 < 1+δ := by linarith
  dsimp only
  have m : 1 - 2*δ/(1+δ)/2 = 1/(1+δ) := by field_simp; ring
  rw [m]
  refine ⟨(le_div_iff₀ e).mpr (by linarith), (div_le_div_iff_of_pos_right e).mpr (by linarith),?_,?_⟩ <;>
    field_simp <;> ring

theorem perPoint (a b : ℝ) (pa : 0 ≤ a) (ab : a ≤ b) (n d m : ℕ)
    (dm : d ≤ m) (mn : m ≤ n) :
    b^d * a^(n-d) ≤ b^m * a^(n-m) := by
  have p := pow_le_pow_left₀ pa ab (m-d)
  rw [show n-d=(m-d)+(n-m) by omega,pow_add]
  calc
    _ ≤ b^d * (b^(m-d) * a^(n-m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (pow_nonneg pa _))
        (pow_nonneg (pa.trans ab) _)
    _ = _ := by rw [← mul_assoc,←pow_add,Nat.add_sub_of_le dm]

end Library121
