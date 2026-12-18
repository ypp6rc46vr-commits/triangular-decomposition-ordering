import Check119.Four121
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Stagger121
open Finset

-- Either depth or variable may serve as the slot.
theorem capacity {b N : ℕ} (first : Fin b → Fin N) (d : Fin b → Fin N → ℕ)
    (m : Fin b → ℕ) (P : ℕ)
    (base : ∀ i j, 1≤d i j) (sep : ∀ i,m i≤d i (first i))
    (cost : ∀ j, ∑ i,d i j ≤ P) :
    ∑ i,m i ≤ b + (univ.image first).card * (P-b) := by
  let S := univ.image first
  have room (j : Fin N) : ∑ i,(d i j-1) ≤ P-b := by
    have he : ∑ i,d i j=(∑ i,(d i j-1))+b := by
      calc
        _ = ∑ i, ((d i j-1)+1) := sum_congr rfl (fun i _ => (Nat.sub_add_cancel (base i j)).symm)
        _ = _ := by rw [sum_add_distrib];simp
    have := cost j
    omega
  calc
    _ ≤ ∑ i, (1+∑ j ∈ S,(d i j-1)) := by
      refine sum_le_sum ?_
      intro i _
      have hi : first i ∈ S := mem_image_of_mem _ (mem_univ _)
      have h := single_le_sum (f := fun j => d i j-1) (fun _ _ => Nat.zero_le _) hi
      dsimp only at h
      have := sep i
      omega
    _ = b+∑ j ∈ S,∑ i,(d i j-1) := by rw [sum_add_distrib,sum_comm (s:=univ) (t:=S)];simp
    _ ≤ b+∑ _j ∈ S,(P-b) := Nat.add_le_add_left (sum_le_sum (fun j _ => room j)) _
    _ = _ := by simp [S]

theorem slots {b N : ℕ} (first : Fin b → Fin N) :
    (univ.image first).card ≤ min b N := by
  exact le_min (by simpa using card_image_le (s:=univ) (f:=first))
    (by simpa using card_le_univ (univ.image first))

theorem bounds (b N M P s : ℕ) (h : M≤b+s*(P-b)) (c : b≤P)
    (bs : s≤b) (ns : s≤N) (n : 1≤N) :
    M≤N*P ∧ M+b*b≤b*(P+1) := by

  have a := Nat.mul_le_mul_right (P-b) ns
  have e := Nat.mul_le_mul_right (P-b) bs
  have v : N*(P-b)+N*b=N*P := by rw [← Nat.mul_add, Nat.sub_add_cancel c]
  have w : b*(P-b)+b*b=b*P := by rw [← Nat.mul_add, Nat.sub_add_cancel c]
  have t := Nat.mul_le_mul_right b n
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem square (M P b : ℕ) (h : M+b*b≤b*(P+1)) : 4*M≤(P+1)^2 := by
  nlinarith [sq_nonneg ((P:ℤ)+1-2*(b:ℤ)), show (M:ℤ)+b*b≤b*(P+1) by exact_mod_cast h]

theorem upper {b N : ℕ} (first : Fin b → Fin N) (inj : Function.Injective first)
    (d : Fin b → Fin N → ℕ) (u : ℕ) (light : ∀ i j, j≠first i → d i j≤6)
    (big : ∀ i,d i (first i)≤u) (j : Fin N) :
    ∑ i,d i j ≤ 6*b+u := by
  calc
    _ ≤ ∑ i, (6+if first i=j then u else 0) := by
      apply sum_le_sum
      intro i _
      split
      · rename_i h
        rw [←h]
        exact (big i).trans (Nat.le_add_left _ _)
      · rename_i h
        simpa using light i j (Ne.symm h)
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_filter]
      have h : (univ.filter (fun i => first i=j)).card≤1 := by
        apply card_le_one.mpr
        intro i hi k hk
        exact inj ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
      simp only [sum_const,card_univ,Fintype.card_fin]
      change b*6+_ * u ≤ _
      rw [Nat.mul_comm b]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right u h) _
end Stagger121
