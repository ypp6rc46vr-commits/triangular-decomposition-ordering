import Check119.Background
namespace Cycle119
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def step : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x i := 2*x i - x (i+1)
  map_add' x y := by ext i; simp only [Pi.add_apply];ring
  map_smul' a x := by ext i;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def Solves (x : Fin n → ℂ) := ∀ i, (2*x i-x (i+1)-1)*(2*x i-x (i+1)-2)=0

def back (j : Fin n) : Equiv.Perm (Fin n) := Equiv.subLeft (j-1)

def read (j : Fin n) : (Fin n → Fin 2) ≃ Fin (2^n) :=
  ((back j).symm.arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv

theorem telescope (x : Fin n → ℂ) (j : Fin n) :
    (∑ i : Fin n, step x (back j i)*2^i.val) = ((2:ℂ)^n-1)*x j := by
  let f (i : ℕ) := x (j-(Nat.cast i : Fin n)) * 2^i
  have a (i : Fin n) : step x (back j i)*2^i.val = f (i.val+1) - f i.val := by
    have p : j - (Nat.cast i.val + 1) = back j i := by
      change j - (Nat.cast i.val + 1) = j-1-i
      rw [Fin.cast_val_eq_self]
      abel
    have q : back j i + 1 = j - (Nat.cast i.val : Fin n) := by rw [← p];abel
    change (2*x (back j i)-x (back j i+1))*_ = _
    unfold f
    rw [Nat.cast_add,Nat.cast_one,p,q,pow_succ]
    ring
  simp_rw [a]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i),sum_range_sub]
  simp [f];ring

theorem large (n : ℕ) [NeZero n] : 1 < (2:ℕ)^n :=
  one_lt_pow₀ (by decide) (NeZero.ne _)

theorem denom (n : ℕ) [NeZero n] : (2:ℂ)^n-1 ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast (large n).ne'

theorem bij : Function.Bijective (step (n:=n)) := by
  have a : Function.Injective (step (n:=n)) := by
    intro x y e
    funext j
    apply mul_left_cancel₀ (denom n)
    rw [← telescope,← telescope,e]
  exact ⟨a,LinearMap.surjective_of_injective a⟩

noncomputable def decode : (Fin n → Fin 2) ≃ {x : Fin n → ℂ // Solves x} := by
  let f (w : Fin n → Fin 2) := fun i => (w i).val + (1:ℂ)
  let e := Equiv.ofBijective (step (n:=n)) bij
  have good (w : Fin n → Fin 2) : Solves (e.symm (f w)) := by
    intro i
    have a : step (e.symm (f w)) i = f w i := congrFun (e.apply_symm_apply (f w)) i
    change (step (e.symm (f w)) i-1)*(step (e.symm (f w)) i-2)=0
    rw [a];unfold f
    have h := (w i).isLt
    rcases (show (w i).val = 0 ∨ (w i).val = 1 by omega) with l|l <;> norm_num [l]
  refine Equiv.ofBijective (fun w => ⟨_,good w⟩) ⟨?_,?_⟩
  · intro x y h
    have h1 : e.symm (f x) = e.symm (f y) := congrArg (fun z : {x : Fin n → ℂ // Solves x} => z.val) h
    have a := e.symm.injective h1
    funext i
    have z := congrFun a i
    simp only [f,add_left_inj,Nat.cast_inj] at z
    exact Fin.ext z
  rintro ⟨x,h⟩
  have hh (i) : ∃ u : Fin 2, (u.val:ℂ)+1 = step x i := by
    have z : (step x i-1)*(step x i-2)=0 := h i
    rcases mul_eq_zero.mp z with a|a
    · exact ⟨0,by simp [sub_eq_zero.mp a]⟩
    exact ⟨1,by norm_num [sub_eq_zero.mp a]⟩
  choose w hw using hh
  exact ⟨w,Subtype.ext (e.symm_apply_eq.mpr (funext hw))⟩

theorem digits (w : Fin n → Fin 2) (i : Fin n) :
    step (decode w).val i = (w i).val+(1:ℂ) := by
  exact congrFun ((Equiv.ofBijective (step (n:=n)) bij).apply_symm_apply
    (fun k => (w k).val + (1:ℂ))) i
end Cycle119
#print axioms Cycle119.telescope
#print axioms Cycle119.bij
#print axioms Cycle119.decode
#print axioms Cycle119.digits
