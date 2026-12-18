import Check119.PathMaxCost
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Choose.Sum
namespace Path119
open Finset
variable {n : ℕ} (τ : Equiv.Perm (Fin n))

/-- At each deletion in reverse order the removed vertex is extreme among remaining vertices. -/
def Peo : Prop := ∀ i j k, i < k → j < k → τ i < τ k → τ k < τ j → False

def IntervalPrefixes : Prop := ∀ i j k, τ i < τ k → τ k < τ j → k ≤ max i j

theorem peo_iff : Peo τ ↔ IntervalPrefixes τ := by
  constructor
  · intro h i j k a b
    by_contra! c
    exact h i j k (max_lt_iff.mp c).1 (max_lt_iff.mp c).2 a b
  intro h i j k a b c d
  exact (not_le_of_gt (max_lt a b)) (h i j k c d)

variable [NeZero n]

theorem peo_jump (pe : Peo τ) (i : Fin n) (hi : i ≠ 0) : jump τ i ≤ 1 := by
  have pos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
  have d : (τ i).val ≤ depth τ i.val := by
    by_contra! e
    let x : Fin n := ⟨depth τ i.val,e.trans (τ i).isLt⟩
    let k := τ.symm x
    have a : (τ k).val = depth τ i.val := by simp [k,x]
    have first := le_depth τ 0 (k:=i.val) pos
    have h := (peo_iff τ).mp pe 0 i k (by omega) (by omega)
    have b := le_depth τ k (k:=i.val) (by
      have : k ≠ i := by intro hi';rw [hi'] at a;omega
      rw [max_eq_right (Fin.zero_le _)] at h
      exact lt_of_le_of_ne h (fun e => this (Fin.ext e)))
    omega
  rw [jump,depth_succ]
  omega

theorem peo_height (pe : Peo τ) : height τ = (τ 0).val+1 := by
  rw [←jump_first]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (jump_le_height τ _)
  by_cases h : i = 0
  · rw [h]
  exact le_trans (peo_jump τ pe i h) (by rw [jump_first];omega)

theorem peo_C (pe : Peo τ) : C τ = 2^((τ 0).val+1) := by rw [C,peo_height τ pe]

theorem peo_L (pe : Peo τ) : L τ = 2^((τ 0).val+1) + 2*n - ((τ 0).val+1) - 1 := by
  let s := (univ : Finset (Fin n)).erase 0
  have e : (∑ i ∈ s, 2 ^ jump τ i) = ∑ i ∈ s, (jump τ i + 1) :=
    sum_congr rfl fun i hi => ((pow_min_iff _).mpr (peo_jump τ pe i (mem_erase.mp hi).1)).symm
  have a : (∑ i ∈ s, jump τ i) + jump τ 0 = n :=
    (sum_erase_add _ _ (mem_univ _)).trans (sum_jump τ)
  have b : s.card + 1 = n := by simpa [s] using card_erase_add_one (mem_univ (0:Fin n))
  have l : (∑ i ∈ s, 2 ^ jump τ i) + 2 ^ jump τ 0 = L τ := sum_erase_add _ _ (mem_univ _)
  rw [e,sum_add_distrib,sum_const,smul_eq_mul,mul_one,jump_first] at l
  rw [jump_first] at a
  omega
end Path119
#print axioms Path119.peo_iff
#print axioms Path119.peo_jump
#print axioms Path119.peo_height
#print axioms Path119.peo_C
#print axioms Path119.peo_L
