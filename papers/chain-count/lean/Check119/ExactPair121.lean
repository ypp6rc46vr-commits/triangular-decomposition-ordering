import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ExactPair121
open Finset

theorem hall {X J Z : Type} [Fintype X] [Fintype J] [DecidableEq Z]
    (slot : J → X → Z) (w : J → ℝ)
    (pos : ∀ j, 0 ≤ w j) (h : 1 ≤ ∑ j, w j)
    (cap : ∀ j z, ((univ.filter fun x => slot j x = z).card:ℝ) * w j ≤ 1) :
    ∃ f : X → J × Z, Function.Injective f ∧ ∀ x, (f x).2 = slot (f x).1 x := by
  classical
  let t := fun x => univ.image fun j => (j,slot j x)
  suffices ∀ S : Finset X, S.card ≤ (S.biUnion t).card by
    obtain ⟨f, hf, hz⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp this
    refine ⟨f,hf,fun x => ?_⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp (hz x)
    rw [←eq]
  intro S
  let f (x : X) (z : J × Z) := if slot z.1 x = z.2 then w z.1 else 0
  have hl (x : X) (hx : x ∈ S) : 1 ≤ ∑ z ∈ S.biUnion t, f x z := by
    have he : ∑ z ∈ t x, f x z = ∑ j, w j := by
      unfold t
      rw [sum_image (by intro a _ b _ eq; exact congrArg Prod.fst eq)]
      simp [f]
    rw [←he] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem t hx)
      (fun z _ _ => by unfold f; split <;> simp [pos]))
  have hu (z : J × Z) : ∑ x ∈ S, f x z ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => by unfold f;split <;> simp [pos])).trans ?_
    simp only [f, ←sum_filter,sum_const,nsmul_eq_mul]
    exact cap _ _
  have a := sum_le_sum hl
  rw [sum_comm] at a
  have b := a.trans (sum_le_sum fun z _ => hu z)
  simpa using b

theorem odd {r : ℕ} (a b N : ℕ) (sum : a+b=N) (order : a≤b) (near : b≤a+1)
    (count : 2^(r+2) ≤ 3*N) :
    2^(r+1) ≤ 2*a+b ∧ 2^(r+1) ≤ a+2*b := by
  rw [pow_succ] at count
  omega

theorem envelope {a b x : ℝ} (ha : 0≤a) (hb : a≤b) (h : b ≤ 2*a)
    (hx : 0<x) (sep : x ≤ 1 ∨ 2 ≤ x) : 2*a+b ≤ 2*a/x + b*x := by
  rw [←sub_le_iff_le_add,le_div_iff₀ hx]
  cases sep with
  | inl le =>
    have h1 : 0 ≤ 2*a-b*x := by nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr le) h1]
  | inr ge =>
    have h1 : 0 ≤ b*x-2*a := by nlinarith
    linarith [mul_nonneg (by linarith : 0≤x-1) h1]

theorem even {a x : ℝ} (ha : 0≤a) (hx : 0<x) : 2*a ≤ a/x+a*x := by
  rw [←sub_le_iff_le_add,le_div_iff₀ hx]
  linarith [mul_nonneg ha (sq_nonneg (x-1))]

theorem tilt (n d : ℕ) (h : d ≤ n) :
    (1/2:ℝ)^n*(1/2:ℝ)^d = (3/4:ℝ)^n*(1/3:ℝ)^d*(2/3:ℝ)^(n-d) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add,pow_add]
  calc
    _ = ((1/2:ℝ)*(1/2))^d * (1/2:ℝ)^k := by rw [mul_pow];ring
    _ = ((3/4:ℝ)*(1/3))^d * ((3/4:ℝ)*(2/3))^k := by norm_num
    _ = _ := by rw [mul_pow,mul_pow]; ring

end ExactPair121
