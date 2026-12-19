import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Prior121

theorem weights (t j : ℕ) :
    (2^(j+1)*t.choose (j+1))*(j+1) = (2^j*t.choose j)*(2*(t-j)) := by
  rw [mul_assoc,Nat.choose_succ_right_eq,pow_succ]
  ring

theorem even (s j : ℕ) : 2^j*s.choose j ≤ (2*s).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0<j+1 by omega)
    rw [weights, Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul ih (by omega)

theorem odd (s j : ℕ) :
    2^j*(2*s.choose j + (s+1).choose j) ≤ 3*(2*s+1).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases z : j=0
    · subst j
      have one (k : ℕ) : k.choose 1 = k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Nat.choose_succ_succ k 0,Nat.choose_zero_right,ih]; omega
      simp only [zero_add,one,pow_one]
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0<j+1 by omega)
    rw [mul_assoc 3,Nat.choose_succ_right_eq]
    apply le_trans _ (show _ ≤ _ from (Nat.mul_le_mul_right (2*s+1-j) ih).trans_eq (mul_assoc _ _ _))
    rw [show 2^(j+1)*(2*s.choose (j+1) + (s+1).choose (j+1))*(j+1) =
       2*((2^(j+1)*s.choose (j+1))*(j+1))+(2^(j+1)*(s+1).choose (j+1))*(j+1) by ring,
       weights,weights]
    have h := Nat.mul_le_mul_left (2^j*s.choose j) (show 2*(s-j) ≤ 2*s+1-j by omega)
    have k := Nat.mul_le_mul_left (2^j*(s+1).choose j) (show 2*(s+1-j) ≤ 2*s+1-j by omega)
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 h) k).trans_eq (by ring)

def req (n : ℕ) : ℚ := if n%2=0 then 2^(n/2) else (4/3)*2^(n/2)
theorem advance (n : ℕ) : req (n+1) ≤ 3/2 * req n := by
  unfold req
  by_cases e : n%2=0
  · rw [if_pos e,if_neg (by omega),show (n+1)/2=n/2 by omega]
    linarith [show 0 ≤ (2:ℚ)^(n/2) by positivity]
  rw [if_neg e,if_pos (by omega),show (n+1)/2=n/2+1 by omega,pow_succ]
  exact le_of_eq (by ring)

theorem arbitrary (m k : ℕ) : req (m+k) ≤ (3/2)^k*req m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (advance (m+k)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem axes (u v : ℚ) :
    ((u+v)^2=4 ∧ (u-v)^2=4) ↔
      ((u=2 ∨ u= -2) ∧ v=0) ∨ (u=0 ∧ (v=2 ∨ v= -2)) := by
  constructor
  · rintro ⟨a,b⟩
    have h : u*v=0 := by linarith
    rcases mul_eq_zero.mp h with rfl|rfl
    · right
      exact ⟨rfl, or_iff_not_imp_left.mpr (fun hn =>
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show (v-2)*(v+2)=0 by nlinarith)).resolve_left (sub_ne_zero.mpr hn)))⟩
    left
    exact ⟨or_iff_not_imp_left.mpr (fun hn =>
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show (u-2)*(u+2)=0 by nlinarith)).resolve_left (sub_ne_zero.mpr hn))),rfl⟩
  · rintro (⟨rfl|rfl,rfl⟩|⟨rfl,rfl|rfl⟩) <;> norm_num

theorem pull (u v z : ℚ) :
    (u*(u^2-4)=0 ∧ v=z*(1-u^2/4)) ↔
      ((u=2 ∨ u= -2) ∧ v=0) ∨ (u=0 ∧ v=z) := by
  constructor
  · rintro ⟨h,rfl⟩
    rcases mul_eq_zero.mp h with rfl|r
    · right; norm_num
    have f : (u-2)*(u+2)=0 := by nlinarith
    rcases mul_eq_zero.mp f with a|a
    · have e : u=2 := by linarith
      rw [e]; norm_num
    · have e : u= -2 := by linarith
      rw [e]; norm_num
  · rintro (⟨rfl|rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

open Real
noncomputable section

def tangent (t x : ℝ) := -x*log t - (1-x)*log (1-t) + (1-x)*log 2

theorem relative (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    x*(log t-log x) ≤ t-x := by
  rcases hx.eq_or_lt with rfl|p
  · simpa using ht.le
  rw [←log_div ht.ne' p.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht p)) p.le).trans
  apply le_of_eq
  field_simp

theorem ordinary (x t : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) (ht : 0 < t) (hs : t < 1) :
    binEntropy x + (1-x)*log 2 ≤ tangent t x := by
  simp only [binEntropy, log_inv, tangent]
  linarith [relative x t hx ht,relative (1-x) (1-t) (by linarith) (by linarith)]

theorem forced (t : ℝ) (ht : 0<t) (hu : t≤1/2) : log 2 ≤ tangent t 1 := by
  have h := log_le_log ht hu
  rw [log_div one_ne_zero (by norm_num),log_one] at h
  unfold tangent
  linarith

theorem average (q t : ℝ) (ht : 1/3 ≤ t) (hu : t ≤ 1/2)
    (avg : t ≤ q ∨ t=1/3) :
    tangent t q ≤ binEntropy t + (1-t)*log 2 := by
  have p : 0 < 1-t := by linarith
  have m : 0 < t := by linarith
  have s := log_le_log p (show 1-t ≤ 2*t by linarith)
  rw [log_mul (by norm_num) m.ne'] at s
  simp only [binEntropy, log_inv, tangent]
  rcases avg with a|a
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr s)]
  have z : log (1-t) = log 2 + log t := by
    rw [←log_mul (by norm_num) m.ne',show 1-t=2*t by linarith]
  rw [z]; exact le_of_eq (by ring)

end
end Prior121
