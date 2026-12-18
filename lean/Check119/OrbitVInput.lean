import Check119.OrbitVComplex
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.Nat.Choose.Factorization
namespace Orbit119
noncomputable section
open Polynomial Finset

abbrev Bi := Polynomial ℚ[X]
def lin (i : ℕ) : Bi := C (X-C (i:ℚ))
def sideF (m : ℕ) := ∏ i ∈ idx m,lin i
def sideG (m : ℕ) : Bi := ∑ i ∈ idx m,(∏ j ∈ (idx m).erase i,lin j)*(X^i-C (C 2))

theorem lin_eval (i : ℕ) (x y : ℂ) : aevalAeval x y (lin i)=x-i := by
  simp [lin,aevalAeval,aeval]

theorem X_eval (x y : ℂ) : aevalAeval x y (X : Bi)=y := by
  simp [aevalAeval,aeval]

theorem sideF_spec (m : ℕ) (x y : ℂ) :
    aevalAeval x y (sideF m)=0 ↔ ∃ i ∈ idx m,x=i := by
  simp [sideF,lin_eval,prod_eq_zero_iff,sub_eq_zero]

theorem sideG_spec {m i : ℕ} (h : i ∈ idx m) (y : ℂ) :
    aevalAeval (i:ℂ) y (sideG m)=0 ↔ y^i=2 := by
  have t : aevalAeval (i:ℂ) y (C (C (2:ℚ)))=2 := by simp [aevalAeval,aeval]
  have ne : (∏ j ∈ (idx m).erase i,((i:ℂ)-j)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr fun e => (mem_erase.mp hj).1 (Nat.cast_injective (R:=ℂ) e).symm
  rw [sideG,_root_.map_sum,sum_eq_single_of_mem i h]
  · simp only [map_mul,_root_.map_prod,lin_eval,map_sub,map_pow,X_eval,t,mul_eq_zero,
      ne,false_or,sub_eq_zero]
  intro j _ n
  rw [map_mul,_root_.map_prod,prod_eq_zero (mem_erase.mpr ⟨n.symm,h⟩) (by rw [lin_eval,sub_self]),zero_mul]

theorem side_spec (m : ℕ) (x y : ℂ) :
    (aevalAeval x y (sideF m)=0 ∧ aevalAeval x y (sideG m)=0) ↔ oneSide m x y := by
  rw [sideF_spec]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,t⟩
    exact ⟨i,hi,rfl,(sideG_spec hi _).mp t⟩
  rintro ⟨i,hi,rfl,t⟩
  exact ⟨⟨i,hi,rfl⟩,(sideG_spec hi _).mpr t⟩

def four (m : ℕ) (u v : Bool) :=
  (if u then sideG m else sideF m) * Bivariate.swap (if v then sideG m else sideF m)

theorem four_spec (m : ℕ) (x y : ℂ) :
    (∀ u v,aevalAeval x y (four m u v)=0) ↔ target m x y := by
  rw [target,←side_spec,←side_spec]
  simp only [Bool.forall_bool,four,Bool.false_eq_true,↓reduceIte,map_mul,
    Bivariate.aevalAeval_swap,mul_eq_zero]
  tauto

theorem choose_le_L {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : k < m) :
    (m-1).choose k ≤ L m := by
  apply Nat.le_of_dvd (Lpos m)
  apply (Nat.factorization_le_iff_dvd (Nat.choose_pos (by omega : k ≤ m-1)).ne' (Lpos m).ne').mp
  intro p
  by_cases hp : p.Prime
  · apply (hp.pow_dvd_iff_le_factorization (Lpos m).ne').mp
    have le : p^((m-1).choose k).factorization p ≤ m-1 := Nat.pow_factorization_choose_le (by omega)
    have pos := Nat.pow_pos (n:=((m-1).choose k).factorization p) hp.pos
    by_cases eq : p^((m-1).choose k).factorization p = 1
    · rw [eq];exact one_dvd _
    exact dvd_lcm (s:=idx m) (f:=id) (b:=p^((m-1).choose k).factorization p)
      (mem_Icc.mpr (by omega))
  rw [Nat.factorization_eq_zero_of_non_prime _ hp]
  exact zero_le _

theorem exponential {m : ℕ} (hm : 2 ≤ m) : 2^(m-1) ≤ m*L m := by
  rw [←Nat.sum_range_choose,show m-1+1=m by omega]
  calc
    _ ≤ ∑ _k ∈ range m,L m := sum_le_sum fun k hk => choose_le_L hm k (mem_range.mp hk)
    _ = _ := by simp
end
end Orbit119
#print axioms Orbit119.four_spec
#print axioms Orbit119.exponential
