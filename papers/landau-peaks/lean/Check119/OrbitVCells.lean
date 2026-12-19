import Check119.OrbitVChain
import Mathlib.FieldTheory.Separable
namespace Orbit119
noncomputable section
open Polynomial Finset
abbrev J := ℕ × Bool
def cells (m : ℕ) := idx m ×ˢ (univ : Finset Bool)
def factor (a : J) : ℚ[X] := if a.2 then X^a.1-C 2 else X-C (a.1:ℚ)
def belongs (a : J) (x : ℂ) : Prop := if a.2 then x^a.1=2 else x=a.1
def extendsAt (a : J) (y : ℂ) : Prop := if a.2 then y=a.1 else y^a.1=2
def first (m : ℕ) := ∏ a ∈ cells m,factor a
def size (m : ℕ) := ∑ i ∈ idx m,(i+1)
theorem cell_mem {m : ℕ} {a : J} : a ∈ cells m ↔ a.1 ∈ idx m := by simp [cells]
theorem factor_eval (a : J) (x : ℂ) : aeval x (factor a)=0 ↔ belongs a x := by
  unfold factor belongs;split <;> simp [sub_eq_zero]
theorem target_iff (m : ℕ) (x y : ℂ) :
    target m x y ↔ ∃ a ∈ cells m,belongs a x ∧ extendsAt a y := by
  constructor
  · rintro (⟨i,h,e,f⟩|⟨i,h,e,f⟩)
    · exact ⟨(i,false),cell_mem.mpr h,e,f⟩
    exact ⟨(i,true),cell_mem.mpr h,f,e⟩
  rintro ⟨⟨i,b⟩,h,e,f⟩
  cases b
  · exact Or.inl ⟨i,cell_mem.mp h,e,f⟩
  exact Or.inr ⟨i,cell_mem.mp h,f,e⟩

theorem power_ne {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) : (i:ℂ)^j≠2 := by
  intro t
  have r : i^j=2 := by exact_mod_cast t
  have q : 4 ≤ i^j := (Nat.pow_le_pow_left hi 2).trans (Nat.pow_le_pow_right (by omega) hj)
  omega

theorem uniqueCell {m : ℕ} {a b : J} (ha : a ∈ cells m) (hb : b ∈ cells m)
    {x : ℂ} (e : belongs a x) (f : belongs b x) : a=b := by
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  have hi : 2 ≤ i := (mem_Icc.mp (cell_mem.mp ha)).1
  have hj : 2 ≤ j := (mem_Icc.mp (cell_mem.mp hb)).1
  cases u <;> cases v <;> simp [belongs] at e f ⊢
  · exact Nat.cast_injective (R:=ℂ) (e.symm.trans f)
  · subst x;exact power_ne hi hj f
  · subst x;exact power_ne hj hi e
  have p : (2:ℂ)^i=2^j := by calc
    _ = (x^j)^i := by rw [f]
    _ = (x^i)^j := by rw [←pow_mul,mul_comm, pow_mul]
    _ = _ := by rw [e]
  have q : (2:ℕ)^i=2^j := by exact_mod_cast p
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) q

theorem coFactors {m : ℕ} (a : J) (ha : a ∈ cells m) (b : J) (hb : b ∈ cells m)
    (ne : a ≠ b) : IsCoprime (factor a) (factor b) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ (factor a) (factor b)).mpr
  intro x
  by_cases t : aeval x (factor a)=0
  · exact Or.inr fun v => ne (uniqueCell ha hb ((factor_eval a x).mp t) ((factor_eval b x).mp v))
  exact Or.inl t

theorem first_spec (m : ℕ) :
    (first m).Monic ∧ (first m).natDegree=size m ∧ (first m).Separable ∧
    ∀ x : ℂ,aeval x (first m)=0 ↔ ∃ a ∈ cells m,belongs a x := by
  have mons (a : J) (h : a ∈ cells m) : (factor a).Monic := by
    have l := (mem_Icc.mp (cell_mem.mp h)).1
    unfold factor;split
    · exact monic_X_pow_sub_C _ (by omega)
    exact monic_X_sub_C _
  refine ⟨monic_prod_of_monic _ _ mons,?_,separable_prod' (@coFactors m) ?_,?_⟩
  · rw [first,natDegree_prod_of_monic _ _ mons,cells,sum_product]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    change ((X:ℚ[X])^i-C 2).natDegree + ((X:ℚ[X])-C (i:ℚ)).natDegree=i+1
    rw [natDegree_X_pow_sub_C,natDegree_X_sub_C]
  · intro a ha
    have l := (mem_Icc.mp (cell_mem.mp ha)).1
    unfold factor;split
    · exact separable_X_pow_sub_C _ (by exact_mod_cast (show a.1 ≠ 0 by omega)) (by norm_num)
    exact separable_X_sub_C
  intro x
  simp [first,map_prod,prod_eq_zero_iff,factor_eval]
end
end Orbit119
#print axioms Orbit119.uniqueCell
#print axioms Orbit119.coFactors
#print axioms Orbit119.first_spec
