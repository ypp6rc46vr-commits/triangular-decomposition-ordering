import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
namespace Order122
open Polynomial Finset

-- The third root of any monic cubic with the pair ±r is minus the quadratic coefficient.
theorem third {r a b c : ℂ} (nr : r≠0)
    (p : r^3+a*r^2+b*r+c=0) (q : (-r)^3+a*(-r)^2+b*(-r)+c=0) :
    (-a)^3+a*(-a)^2+b*(-a)+c=0 := by
  have h : b= -r^2 := by
    apply mul_left_cancel₀ nr
    linear_combination p/2-q/2
  rw [h]
  linear_combination p/2+q/2

theorem fieldBlock (K : Subfield ℂ) (r : ℂ) (miss : r∉K)
    (P : ℂ[X]) (mon : P.Monic) (coef : ∀ i,P.coeff i∈K)
    (exactPair : ∀ x,P.eval x=0 ↔ x=r ∨ x= -r) (other : 3≤P.natDegree) :
    4≤P.natDegree := by
  by_contra! h
  have deg : P.natDegree=3 := by omega
  have c : P.coeff 3=1 := deg ▸ mon.coeff_natDegree
  have e (x : ℂ) : P.eval x=x^3+P.coeff 2*x^2+P.coeff 1*x+P.coeff 0 := by
    rw [eval_eq_sum_range,deg]
    norm_num [sum_range_succ,c]
    ring
  have u := (exactPair r).mpr (Or.inl rfl)
  have v := (exactPair (-r)).mpr (Or.inr rfl)
  rw [e] at u v
  have z : r≠0 := fun eq => miss (eq.symm ▸ K.zero_mem)
  have y := third z u v
  rw [← e] at y
  rcases (exactPair _).mp y with k|k
  · exact miss (k ▸ K.neg_mem (coef 2))
  exact miss ((neg_inj.mp k) ▸ coef 2)

theorem transfer (K : Subfield ℂ) (x z r : ℂ) (hx : x∈K) (hz : z∈K)
    (e : (z-x)^2=r^2) : r∈K := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
  · exact eq ▸ K.sub_mem hz hx
  exact K.neg_mem_iff.mp (eq ▸ K.sub_mem hz hx)

theorem pairPoint {A B u v : ℂ} (ha : A≠0) (hb : B≠0) :
    (B*u^2+A*v^2=4*A*B ∧ u*v=0) ↔
      (u^2=4*A ∧ v=0) ∨ (v^2=4*B ∧ u=0) := by
  constructor
  · rintro ⟨h,e⟩
    rcases mul_eq_zero.mp e with rfl|rfl
    · exact Or.inr ⟨by apply mul_left_cancel₀ ha;linear_combination h,rfl⟩
    exact Or.inl ⟨by apply mul_left_cancel₀ hb;linear_combination h,rfl⟩
  rintro (⟨h,rfl⟩|⟨h,rfl⟩) <;> simp [h] <;> ring

-- At U=0 the three X values are -4r, 0, 4r. Adding ±s gives at least four values.
theorem zFour {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    ({-4*r-s,-s,4*r-s,4*r+s} : Finset ℝ).card=4 := by
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals simp only [mem_insert,mem_singleton] <;> push Not
  all_goals repeat' apply And.intro
  all_goals linarith
end Order122
