import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Affine122
open Finset

theorem substitute (a b c u v : ℤ) (x : a-u+v=0) (y : c-a-u=0)
    (z : b-c+v=0) (sb : -1≤b ∧ b≤1) :
    u=v ∧ a=0 ∧ c=u ∧ b=0 := by omega

theorem advance (x d : ℤ) (h : 1≤x) (b : -1≤d) : 1≤2*x+d := by omega

theorem carry (x : ℕ → ℤ) (s : ℕ → ℤ) (l : ℕ) (h : 1≤x l)
    (rec : ∀ i,x (i+1)=2*x i+s (i+1)) (cap : ∀ i,-1≤s i) :
    ∀ j,l≤j → 1≤x j := by
  intro j a
  induction j,a using Nat.le_induction with
  | base => exact h
  | succ i _ ih => rw [rec];exact advance _ _ ih (cap _)

theorem tail (x : ℕ → ℤ) (L i : ℕ) (h : i≤L)
    (nn : ∀ j,0≤x j) (last : 1≤x L) :
    1≤∑ j∈range (L+1),if i≤j then (2:ℤ)^(j-i)*x j else 0 := by
  have e : 1≤(2:ℤ)^(L-i) := one_le_pow₀ (by norm_num)
  rw [sum_range_succ,if_pos h]
  exact le_add_of_nonneg_of_le (sum_nonneg (by
    intro j _
    split
    · exact mul_nonneg (by positivity) (nn j)
    exact le_rfl)) (one_le_mul_of_one_le_of_one_le e last)

theorem lower (A P : ℚ) (large : 16≤A) (small : |P|≤9/16) :
    1<A+P := by linarith [(abs_le.mp small).1]

theorem recur (a b s t : ℤ) (d : a+2≤b) (u : s=0 ∨ s=2) (v : t=0 ∨ t=2) :
    2*a+s+2≤2*b+t := by omega

theorem inverse {V : Type} [AddCommGroup V] (A P : V →+ V) (cancel : ∀ x,P (A x)=x)
    (x y : V) :
    let u := A x+y
    let v := x+(P y+A y)
    P (v-P u)=y ∧ P (u-P (v-P u))=x := by
  intro u v
  have a : v-P u=A y := by
    dsimp [u,v]
    rw [map_add,cancel,← add_assoc,add_sub_cancel_left]
  rw [a,cancel]
  simp [u,cancel]

theorem word (x y : ℕ → ℕ) (b c : ℕ → ℕ)
    (recX : ∀ i,x (i+1)=2*x i+b i) (recY : ∀ i,y (i+1)=2*y i+c i)
    (bx : ∀ i,b i≤1) (cy : ∀ i,c i≤1)
    (n : ℕ) (e : x n=y n) : ∀ i<n,b i=c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recX,recY] at e
    have := bx n
    have := cy n
    intro i hi
    by_cases h : i=n
    · subst i;omega
    exact ih (by omega) i (by omega)

theorem accumulator (P D : ℕ → ℤ) (start : D 0=1)
    (rec : ∀ k,D (k+1)=D k+(P (k+1)-P k)^2) (n : ℕ) :
    1≤D n ∧ (D n=1 → ∀ i≤n,P i=P 0) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [rec]
    have a := sq_nonneg (P (n+1)-P n)
    constructor
    · linarith [ih.1]
    intro eq i hi
    have b := ih.2 (by linarith [ih.1])
    by_cases h : i=n+1
    · have z : (P (n+1)-P n)^2=0 := by linarith [ih.1]
      rw [h,sub_eq_zero.mp (sq_eq_zero_iff.mp z),b n le_rfl]
    exact b i (by omega)

theorem signs (w v σ : ℤ) (a : w-2=0) (b : v-w+σ=0) (bit : σ=1 ∨ σ= -1) :
    (σ=1 ∧ v=1) ∨ (σ= -1 ∧ v=3) := by omega
end Affine122
