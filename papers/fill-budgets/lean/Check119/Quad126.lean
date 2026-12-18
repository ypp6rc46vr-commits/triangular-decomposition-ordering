import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Quad126
open Finset

theorem alternating (m r : ℕ) :
    (∑ i∈range (r+1),(-1:ℤ)^i*((m+1).choose i:ℤ)) =
    (-1:ℤ)^r*(m.choose r:ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ',pow_succ,Nat.cast_add]
    ring

theorem taylor (t D a : ℕ) (h : D≤t) (g : a<D) :
    (∑ i∈range (D-a),(-1:ℤ)^i*((t.choose (a+i)*(a+i).choose a:ℕ):ℤ)) =
    (-1:ℤ)^(D-1-a)*(t.choose a:ℤ)*((t-a-1).choose (D-1-a):ℤ) := by
  have u : t-a-1+1=t-a := by omega
  have v : D-a=D-1-a+1 := by omega
  have e := alternating (t-a-1) (D-1-a)
  rw [u,← v] at e
  convert congrArg (fun y : ℤ => (t.choose a:ℤ)*y) e using 1
  · dsimp
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have b := mem_range.mp hi
    rw [← Nat.cast_mul,Nat.choose_mul (by omega : a+i≤t) (by omega : a≤a+i),Nat.add_sub_cancel_left,Nat.cast_mul]
    ring
  · dsimp; ring

theorem survives (t D a : ℕ) (h : D≤t) (g : a<D) :
    (∑ i∈range (D-a),(-1:ℤ)^i*((t.choose (a+i)*(a+i).choose a:ℕ):ℤ)) ≠ 0 := by
  rw [taylor _ _ _ h g]
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) _)
  · exact_mod_cast (Nat.choose_pos (by omega : D-1-a≤t-a-1)).ne'
  · exact_mod_cast (Nat.choose_pos (by omega : a≤t)).ne'

theorem firstThree (M D : ℕ) (m : 2≤M) (d : 2*M≤D) :
    M+2≤D ∧ M+2-2≥M ∧ M+2-3<M := by omega

theorem laterThree (D u : ℕ) (d : 4≤D) (small : u≤D/2) :
    D-2≥u ∧ D-3<D := by omega

theorem square (x y : ℤ) (h : (x-2*y+1)*(x-2*y)=0) :
    x^2=(4*y-1)*x-4*y^2+2*y := by linarith
end Quad126
