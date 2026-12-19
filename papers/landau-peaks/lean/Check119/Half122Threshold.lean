import Check119.Half122Budget
import Mathlib.Tactic.Positivity
namespace Half122
open Finset

def initial (h : ℕ) := (range h).lcm (fun j => j+1)

theorem binomial (n : ℕ) (hn : 0<n) : 2^n≤(n+1)*initial (n+1) := by
  have pos : 0<initial (n+1) := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _)
  rw [← Nat.sum_range_choose,← card_range (n+1),← smul_eq_mul,← sum_const,card_range]
  apply sum_le_sum
  intro j hj
  apply Nat.le_of_dvd pos
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  have h := (hp.pow_dvd_iff_le_factorization
    (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))).ne').mp hk
  have l : p^k≤n := (Nat.pow_le_pow_right hp.pos h).trans (Nat.pow_factorization_choose_le hn)
  have w := pow_pos hp.pos k
  have e : p^k-1∈range (n+1) := mem_range.mpr (by omega)
  have r := Finset.dvd_lcm (f:=fun j : ℕ => j+1) e
  change p^k-1+1 ∣ initial (n+1) at r
  rw [Nat.sub_add_cancel w] at r
  exact r

theorem growth (n : ℕ) (h : 30≤n) : 3*(n+1)*(n+3)^4≤2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    gcongr <;> norm_num

theorem triangular (h : ℕ) : 2*(∑ j∈range h,(j+1))=h*(h+1) := by
  induction h with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,ih];ring

theorem large (s : ℕ) (hs : 1024≤s) (g : ℕ → ℕ)
    (padding : ∀ h,(∑ j∈range h,(j+1))≤s/2 → initial h≤g (s/2)) :
    2*(s^2+s)<g (s/2) := by
  have a : 32≤s.sqrt := Nat.le_sqrt.mpr hs
  obtain ⟨n,en⟩ : ∃ n : ℕ,s.sqrt=n+2 := ⟨s.sqrt-2,by omega⟩
  have lo := Nat.sqrt_le s
  have hi := Nat.lt_succ_sqrt s
  rw [en] at lo hi
  have tri : (∑ j∈range (n+1),(j+1))≤s/2 := by
    have t := triangular (n+1)
    have e : (n+1)*(n+1+1)≤s := le_trans (Nat.mul_le_mul_right _ (show n+1≤n+2 by omega)) lo
    omega
  have bound := (growth n (by omega)).trans (binomial n (by omega))
  have l : 3*(n+3)^4≤initial (n+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<n+1 by omega)
    exact (le_of_eq (by ring)).trans bound
  have h : s≤(n+3)^2 := by rw [sq];exact hi.le
  have h' := Nat.pow_le_pow_left h 2
  apply lt_of_lt_of_le _ (l.trans (padding _ tri))
  nlinarith [show ((n+3)^2)^2=(n+3)^4 by ring]
end Half122
