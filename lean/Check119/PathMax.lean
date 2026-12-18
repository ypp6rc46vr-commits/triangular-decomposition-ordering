import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
namespace Path119
open Finset
variable {n : ℕ}

def depth (τ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  (univ.filter (fun i : Fin n => i.val < k)).sup (fun i => (τ i).val + 1)

def jump (τ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := depth τ (i.val + 1) - depth τ i.val

def height (τ : Equiv.Perm (Fin n)) : ℕ := univ.sup (jump τ)
def C (τ : Equiv.Perm (Fin n)) : ℕ := 2 ^ height τ
def L (τ : Equiv.Perm (Fin n)) : ℕ := ∑ i, 2 ^ jump τ i

variable (τ : Equiv.Perm (Fin n))

@[simp] theorem depth_zero : depth τ 0 = 0 := by simp [depth]

theorem le_depth {k : ℕ} (i : Fin n) (h : i.val < k) : (τ i).val + 1 ≤ depth τ k :=
  le_sup (f := fun i => (τ i).val + 1) (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem depth_le (k : ℕ) : depth τ k ≤ n := Finset.sup_le fun i _ => (τ i).isLt

theorem depth_mono : Monotone (depth τ) := by
  intro k l h
  exact Finset.sup_le fun i hi => le_depth τ i ((mem_filter.mp hi).2.trans_le h)

theorem depth_succ (i : Fin n) :
    depth τ (i.val + 1) = max (depth τ i.val) ((τ i).val + 1) := by
  apply le_antisymm _ (max_le (depth_mono τ (Nat.le_succ _)) (le_depth τ i (Nat.lt_succ_self _)))
  apply Finset.sup_le
  intro j hj
  have hj' := (mem_filter.mp hj).2
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with h|h
  · exact le_max_of_le_left (le_depth τ j h)
  rw [Fin.ext h]
  exact le_max_right _ _

theorem depth_end : depth τ n = n := by
  apply le_antisymm (depth_le τ _)
  by_cases h : n = 0
  · omega
  let y : Fin n := ⟨n-1,by omega⟩
  have a := le_depth τ (τ.symm y) (τ.symm y).isLt
  rw [τ.apply_symm_apply] at a
  exact (show n ≤ y.val+1 from by unfold y; simp;omega).trans a

theorem depth_add_jump (i : Fin n) :
    depth τ i.val + jump τ i = depth τ (i.val+1) :=
  Nat.add_sub_of_le (depth_mono τ (Nat.le_succ _))

theorem depth_sum (f : ℕ → ℕ) :
    (∑ i : Fin n, f (depth τ i.val)) + f n =
      f 0 + ∑ i : Fin n, f (depth τ (i.val + 1)) := by
  have e := (Fin.sum_univ_castSucc (fun i : Fin (n+1) => f (depth τ i.val))).symm.trans
    (Fin.sum_univ_succ _)
  simpa [depth_end τ] using e

theorem sum_jump : ∑ i, jump τ i = n := by
  have h := depth_sum τ id
  simp only [id_eq,zero_add] at h
  simp_rw [← depth_add_jump τ, sum_add_distrib] at h
  exact (Nat.add_left_cancel h).symm

theorem jump_le_height (i : Fin n) : jump τ i ≤ height τ :=
  le_sup (f := jump τ) (mem_univ i)

theorem height_le : height τ ≤ n := by
  apply Finset.sup_le
  intro i _
  exact le_trans (Nat.sub_le _ _) (depth_le τ _)

variable [NeZero n]

@[simp] theorem jump_first : jump τ 0 = (τ 0).val + 1 := by
  rw [jump,depth_succ]
  simp

theorem depth_pos {k : ℕ} (h : 0 < k) : 0 < depth τ k :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_depth τ 0 h)

theorem height_pos : 0 < height τ := by
  have h := jump_le_height τ 0
  rw [jump_first] at h
  omega
end Path119
#print axioms Path119.depth_zero
#print axioms Path119.le_depth
#print axioms Path119.depth_le
#print axioms Path119.depth_mono
#print axioms Path119.depth_succ
#print axioms Path119.depth_end
#print axioms Path119.depth_add_jump
#print axioms Path119.depth_sum
#print axioms Path119.sum_jump
#print axioms Path119.jump_le_height
#print axioms Path119.height_le
#print axioms Path119.jump_first
#print axioms Path119.depth_pos
#print axioms Path119.height_pos
