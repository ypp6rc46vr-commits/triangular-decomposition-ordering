import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace SqSign126
open Finset
open scoped Classical

-- S3: t and the other near coordinates are separated from the outside.
theorem force (a z y : ℕ → ℝ) (U W : Finset ℕ) (t : ℕ) (wt : t∈W) (tu : W⊆U)
    (at1 : a t=1) (zt : z t=1) (yt : y t=0 ∨ y t=1)
    (top : ∀ i∈W,a i*y i≤a i*z i)
    (bits : ∀ i∈U, |y i-z i| ≤ 1)
    (tail : ∑ i∈U \ W, |a i| < 1)
    (eq : ∑ i∈U, a i*z i = ∑ i∈U, a i*y i) : y t=1 := by
  rcases yt with h|h
  · have e : ∑ i∈U, a i*(z i-y i)=0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,eq,sub_self]
    have big : 1 ≤ ∑ i∈W, a i*(z i-y i) := by
      have p := single_le_sum (f:=fun i => a i*(z i-y i))
        (fun i hi => by dsimp; rw [mul_sub]; exact sub_nonneg.mpr (top i hi)) wt
      simpa [at1,zt,h] using p
    have sm : ∑ i∈U \ W, a i*(y i-z i)<1 := by
      refine lt_of_le_of_lt (sum_le_sum ?_) tail
      intro i hi
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bits i (mem_sdiff.mp hi).1)
    rw [← sum_sdiff tu] at e
    have f : ∑ i∈U \ W, a i*(y i-z i)= -∑ i∈U \ W, a i*(z i-y i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      ring
    linarith
  exact h

-- h disjoint blocks. Count on the full product without conditioning on the branch.
theorem cover {h : ℕ} {X : Fin h → Type} [∀ i,Fintype (X i)]
    (w : ∀ i,X i → ℝ) (r : ℝ)
    (nn : ∀ i x,0≤w i x)
    (small : ∀ i,∑ x,w i x≤r*(Fintype.card (X i):ℝ))
    (m : (∀ i,X i) → ℝ)
    (cap : ∀ x,m x≤(h+1:ℝ)*∏ i,w i (x i)) :
    ∑ x,m x≤(h+1:ℝ)*r^h*(Fintype.card (∀ i,X i):ℝ) := by
  apply (sum_le_sum (fun i _ => cap i)).trans
  rw [← mul_sum,← Fintype.prod_sum, mul_assoc,Fintype.card_pi,Nat.cast_prod]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have p := prod_le_prod (s:=univ) (fun i _ => sum_nonneg (s:=univ) (fun x _ => nn i x))
    (fun i _ => small i)
  simpa [prod_mul_distrib] using p

theorem single (a b : ℝ) (eq : a+b=1) (p : a=1/4) :
    a*(1/2)+b*1=7/8 := by linarith

theorem double (p u v : ℝ) (eq : u+v=1) (e : p≤u) :
    u*0+v*1≤1-p := by linarith

-- Leading terms for l ≤ u cancel with the same sign.
theorem cancel (a b c C L R x y : ℝ)
    (f : a=C*L*R+x) (g : b=C*R+y) (l : 0≤L) (e : |x|≤L*c) (d : |y|≤c) :
    |a-L*b|≤2*L*c := by
  rw [f,g,show C*L*R+x-L*(C*R+y)=x-L*y by ring]
  have h := abs_sub x (L*y)
  rw [abs_mul,abs_of_nonneg l] at h
  linarith [mul_le_mul_of_nonneg_left d l]

-- No conditional distribution given a branch is used. Earliest difference
-- is impossible at positions with unique child and fixed anchor.
theorem same {X : Type} (x y : ℕ → X) (n : ℕ)
    (one : ℕ → Prop) (fixed : ∀ i<n,¬one i → x i=y i)
    (child : ∀ i<n,one i → (∀ j<i,x j=y j) → x i=y i) :
    ∀ i<n,x i=y i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases p : one i
    · exact child i hi p (fun j hj => ih j hj (by omega))
    exact fixed i hi p

end SqSign126
