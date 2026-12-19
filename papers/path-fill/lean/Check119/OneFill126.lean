import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OneFill126
open Finset

theorem coefficient (r q : ℕ) :
    (∑ j ∈ range (q+1), (-1:ℤ)^(q-j) * ((r+1).choose j:ℤ)) = r.choose q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : (∑ j ∈ range (q+1), (-1:ℤ)^(q+1-j) * ((r+1).choose j:ℤ)) =
        -∑ j ∈ range (q+1), (-1:ℤ)^(q-j) * ((r+1).choose j:ℤ) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show q+1-j=q-j+1 by omega,pow_succ]
      ring
    rw [sum_range_succ,e,ih,Nat.choose_succ_succ]
    simp

theorem twoSteps (a b : ℕ) (ha : 2≤a) (hb : 2≤b) :
    2*((a-1)+(b-1)) ≤ a*b := by
  have e := Nat.mul_le_mul_left 2 ha
  nlinarith [Nat.mul_le_mul ha hb,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) ha),
    Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hb),Nat.mul_sub a b 2,
    Nat.sub_mul a 2 (b-2),Nat.sub_add_cancel hb,Nat.sub_add_cancel ha,
    Nat.zero_le ((a-2)*(b-2))]

theorem recordRange (K A d : ℕ) (hk : 2*A ≤ K) (hd : K ≤ 2*d) :
    A ≤ d := by omega

theorem block (N d S R Z p t e : ℕ) (h : 0 < S) (z : Z=t/S)
    (hs : S ∣ N) (ht : t<N) (hd : d = p+t+e) (hp : p<R) (he : e≤1) :
    (N-1-t)/S = N/S-1-Z ∧ (R-1-p)+(N-1-t)+(1-e)+d=N+R-1 := by
  obtain ⟨q,rfl⟩ := hs
  rw [Nat.mul_div_cancel_left _ h]
  have a := Nat.mod_add_div t S
  have b := Nat.mod_lt t h
  have g : t/S < q := by rwa [Nat.div_lt_iff_lt_mul h,Nat.mul_comm]
  have u := Nat.mul_sub S (q-1) (t/S)
  have v := Nat.mul_sub S q 1
  have e1 := Nat.mul_le_mul_left S (show 1≤q by omega)
  have e2 := Nat.mul_le_mul_left S (show t/S≤q-1 by omega)
  rw [z]
  constructor
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm];simp only [mul_one] at e1 v;omega
    · rw [Nat.mul_comm (_ + 1) S,Nat.mul_add,mul_one];simp only [mul_one] at e1 v
      omega
  · omega

theorem jumpWindow (h w l p e t R : ℕ) (ph : 0<h) (bound : R < w) (lR : l<R)
    (pR : p<R) (he : e≤1) (d : h*w+l=p+t+e) :
    t/w=h-1+if p+e≤l then 1 else 0 := by
  have pw : 0<w := by omega
  have e1 := Nat.mul_le_mul_right w ph
  split
  · rw [Nat.sub_add_cancel ph]
    apply Nat.div_eq_of_lt_le <;> nlinarith
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.add_zero,Nat.sub_mul,one_mul]
      omega
    · rw [Nat.add_zero, Nat.sub_add_cancel ph]
      omega

theorem retained (a D B s : ℕ) (large : a < 2*(s+(D-1)))
    (bounded : s+1≤B) (pd : 2≤D) : a < 4*(D*B) := by
  have := Nat.mul_le_mul_left D bounded
  nlinarith [Nat.mul_le_mul_right s pd, Nat.sub_le D 1]

theorem signMargin (main error : ℝ) (pos : 0 < main) (loss : 2*|error| ≤ main) :
    0 < main+error := by linarith [neg_le_abs error]

theorem twoWindows (N u : ℕ) (n : 4 ≤ N) :
    (((N+1 ≤ u-1 ∧ u-1 ≤ 2*N-1) ∨ (N+1 ≤ u-2 ∧ u-2 ≤ 2*N-1))
      ↔ N+2 ≤ u ∧ u ≤ 2*N+1) ∧
    (((N+1 ≤ u-1 ∧ u-1 ≤ 2*N-1) ∧ (N+1 ≤ u-2 ∧ u-2 ≤ 2*N-1))
      ↔ N+3 ≤ u ∧ u ≤ 2*N) ∧
    N+2+N+N+(N-2) = 4*N := by omega

theorem bothSlopes (r s a b x : ℝ) (e1 : a+(2*x+1)*b=r)
    (e2 : a+(2*x+2)*b=s) : b=s-r := by linarith

theorem dense (K d D B W : ℕ) (big : K ≤ W*d) (pb : 1 ≤ B)
    (p : d < 4*(D*B)) : K ≤ 4*W*(min d D * B) := by
  rcases le_total d D with l|l
  · rw [min_eq_left l]
    exact big.trans (by nlinarith [Nat.mul_le_mul_left (W*d) pb])
  · rw [min_eq_right l]
    exact big.trans (by nlinarith [Nat.mul_le_mul_left W p.le])

-- C4: a uniform ratio argument for any lower and upper recurrence bounds.
theorem ratio (i m c N γ C e f : ℝ) (pc : 0<c) (pn : 0<N)
    (pf : 0<f) (pm : i < m+1) (h : (m-i+1)*c*N*e ≤ i*f)
    (s : i ≤ C*γ*((m-i+1)*c)) : e/f ≤ C*γ/N := by
  rw [div_le_div_iff₀ pf pn]
  apply le_of_mul_le_mul_left _ (show 0<(m-i+1)*c from mul_pos (by linarith) pc)
  nlinarith only [h,mul_le_mul_of_nonneg_right s pf.le]
end OneFill126
