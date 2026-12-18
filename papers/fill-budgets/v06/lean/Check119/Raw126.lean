import Check119.Quad126
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff
namespace Raw126
open Polynomial Finset

theorem square (x u : ℤ) (h : (x-2*u-1)*(x-2*u-2)=0) :
    x^2=(4*u+3)*x-4*u^2-6*u-2 := by linarith

theorem jump (N u w : ℕ) (h : 0<w) (a : N+1≤u) :
    (u-N)/w = (u-N-1)/w + (if (u-N)%w=0 then 1 else 0) := by
  have d := Nat.mod_add_div (u-N) w
  have b := Nat.mod_lt (u-N) h
  split
  next e =>
    have pp : 1≤(u-N)/w := by
      by_contra hn
      rw [show (u-N)/w=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_not_ge hn))] at d
      simp only [mul_zero] at d
      omega
    have q := Nat.div_le_div_right (show u-N-1≤u-N by omega) (c:=w)
    have q1 : (u-N-1)/w < (u-N)/w := (Nat.div_lt_iff_lt_mul h).mpr (by rw [mul_comm];omega)
    have q2 : (u-N)/w-1 ≤ (u-N-1)/w := (Nat.le_div_iff_mul_le h).mpr (by
      rw [Nat.sub_mul,one_mul,mul_comm];omega)
    omega
  next e =>
    have q := Nat.div_le_div_right (show u-N-1≤u-N by omega) (c:=w)
    have q1 : (u-N)/w ≤ (u-N-1)/w := (Nat.le_div_iff_mul_le h).mpr (by rw [mul_comm];omega)
    omega

noncomputable def A (h : ℕ) : ℤ[X] := (X+C 2)^h-(X+C 1)^h
noncomputable def negB (h : ℕ) : ℤ[X] := (X+C 1)*(X+C 2)^h-(X+C 2)*(X+C 1)^h

theorem lineValues (h : ℕ) :
    (X+C 1)*A h-negB h=(X+C (1:ℤ))^h ∧
    (X+C 2)*A h-negB h=(X+C (2:ℤ))^h := by
  unfold A negB
  simp only [map_one,show C (2:ℤ)=(2:ℤ[X]) by simp]
  constructor <;> ring

theorem twoPow (a : ℕ) (h : 0<a) : 2 ≤ (2:ℤ)^a := by
  have k := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤a by omega)
  exact_mod_cast k

theorem Apos (h i : ℕ) (hi : i<h) : 0 < (A h).coeff i := by
  simp only [A,coeff_sub,coeff_X_add_C_pow,one_pow,one_mul]
  have hc : 0 < (h.choose i : ℤ) := by exact_mod_cast Nat.choose_pos hi.le
  nlinarith [twoPow (h-i) (by omega)]

theorem Bpos (h i : ℕ) (hh : 2≤h) (hi : i+1≤h) : 0 < (negB h).coeff (i+1) := by
  simp only [negB,add_mul,coeff_sub,coeff_add,coeff_X_mul,coeff_C_mul,
    coeff_X_add_C_pow,one_pow,one_mul]
  rcases eq_or_lt_of_le hi with he|hlt
  · have hq : h.choose i=h := by
      rw [show i=h-1 by omega,Nat.choose_symm (by omega),Nat.choose_one_right]
    rw [he,Nat.choose_self,hq,show h-i=1 by omega]
    simp
    omega
  have hc : 0 < (h.choose i : ℤ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hd : 0 ≤ (h.choose (i+1) : ℤ) := by omega
  nlinarith [twoPow (h-i) (by omega),twoPow (h-(i+1)) (by omega)]

theorem Bzero (h : ℕ) (hh : 2≤h) : 0 < (negB h).coeff 0 := by
  simp only [negB,add_mul,coeff_sub,coeff_add,coeff_X_mul_zero,coeff_C_mul,
    coeff_X_add_C_pow,one_pow,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero]
  have k := Nat.pow_le_pow_right (n:=2) (by decide) hh
  have : (4:ℤ) ≤ 2^h := by exact_mod_cast k
  linarith

theorem remainder (J s : ℕ) (hj : 2≤J) (desc : J≤1+2*s) : J≤4*s := by omega

theorem lastCount (N : ℕ) :
    6*(∑ i ∈ range N, (i+2)*(2*(N-(i+1))+1)) =
    N*(N+1)*(2*N+1)+6*N^2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have eq : (∑ i ∈ range n,(i+2)*(2*(n+1-(i+1))+1))=
        (∑ i ∈ range n,(i+2)*(2*(n-(i+1))+1)) + ∑ i ∈ range n, 2*(i+2) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n+1-(i+1)=n-(i+1)+1 by omega]
      ring
    have sm (m : ℕ) : ∑ i ∈ range m,2*(i+2)=m*(m+3) := by
      induction m with
      | zero => simp
      | succ j ih => rw [sum_range_succ,ih];ring
    rw [eq,sm,Nat.sub_self]
    nlinarith

theorem Astop (h i : ℕ) (hi : h≤i) : (A h).coeff i=0 := by
  simp only [A, coeff_sub, coeff_X_add_C_pow,Nat.sub_eq_zero_of_le hi]
  ring

theorem Bstop (h i : ℕ) (hi : h≤i) : (negB h).coeff (i+1)=0 := by
  simp only [negB,add_mul,coeff_sub,coeff_add,coeff_X_mul,coeff_C_mul,
    coeff_X_add_C_pow, Nat.sub_eq_zero_of_le hi,
    Nat.choose_eq_zero_of_lt (show h<i+1 by omega)]
  ring

theorem degreePaths (d j l m k : ℕ) (hd : j+l≤d) (hj : 2≤j)
    (drop : d ≤ m+k) (hk : k<l) : 2<m := by omega

theorem Hwidth (S T A H : ℕ) (h : T*S=max S A) (e : H=min S A) :
    S+A-T*S=H := by omega

theorem rate3 (N : ℕ) :
    2*N^3 ≤ N*(N+1)*(2*N+1)+6*N^2 := by nlinarith
end Raw126
