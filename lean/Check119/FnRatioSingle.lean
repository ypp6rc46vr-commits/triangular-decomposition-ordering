import Check119.FnRatio
namespace FnOpt119
open Finset
open scoped Classical
variable {A V : Type} [Fintype A] (q : V → ℕ) (s : A → Finset V)
  (b : A → V) (cy tree : Finset A)

noncomputable def overhead :=
  tree.card + ∑ a ∈ cy, ∑ v ∈ (s a).erase (b a), q v

omit [Fintype A] in
theorem overhead_empty : overhead q s b ∅ tree = tree.card := by simp [overhead]

theorem total_eq (ne : ∀ a, (s a).Nonempty) (d : Disjoint cy tree) :
    total q s b cy tree = mass s + low (mass s) (value q s) + overhead q s b cy tree := by
  have e (a : A) : extra q s b cy tree a =
      (if a ∈ tree then 1 else 0) +
      (if a ∈ cy then (∑ v ∈ (s a).erase (b a), q v) else 0) := by
    by_cases h : a ∈ cy
    · simp [extra,h,disjoint_left.mp d h]
    simp [extra,h]
  rw [total,sum_add_distrib,base_sum q s ne]
  simp_rw [e]
  rw [sum_add_distrib,←sum_filter,←sum_filter]
  simp [overhead]

theorem no_cycle_gap (ne : ∀ a, (s a).Nonempty) (anchor : ∃ a, a ∉ tree) :
    overhead q s b ∅ tree < 2 * mass s - 1 := by
  obtain ⟨a,ha⟩ := anchor
  have lt : tree.card < Fintype.card A := by
    rw [←card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => ha (h (mem_univ a))⟩
  have m : Fintype.card A ≤ mass s := by
    simpa [mass] using sum_le_sum (s:=univ) (fun a _ => show 1 ≤ (s a).card from card_pos.mpr (ne a))
  rw [overhead_empty]
  omega

omit [Fintype A] in
theorem quadratic_extra (pick : ∀ a ∈ cy, b a ∈ s a)
    (quadratic : ∀ a ∈ cy, ∀ v ∈ s a, q v = 2) :
    overhead q s b cy tree + 2 * cy.card =
      tree.card + 2 * ∑ a ∈ cy, (s a).card := by
  have e (a) (ha : a ∈ cy) :
      (∑ v ∈ (s a).erase (b a), q v) + 2 = 2 * (s a).card := by
    have h := sum_congr (s₁:=(s a).erase (b a)) rfl
      fun v hv => quadratic a ha v (mem_erase.mp hv).2
    rw [h,sum_const,nsmul_eq_mul,Nat.cast_id]
    have := card_erase_add_one (pick a ha)
    omega
  have g := sum_congr rfl e
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum] at g
  unfold overhead
  omega

theorem quadratic_gap (ne : ∀ a, (s a).Nonempty) (d : Disjoint cy tree)
    (has : cy.Nonempty) (pick : ∀ a ∈ cy, b a ∈ s a)
    (quadratic : ∀ a ∈ cy, ∀ v ∈ s a, q v = 2) :
    overhead q s b cy tree < 2 * mass s - 1 := by
  have tree_le : tree.card ≤ ∑ a ∈ tree, (s a).card := by
    simpa using sum_le_sum (s:=tree) (fun a _ => show 1 ≤ (s a).card from card_pos.mpr (ne a))
  have m : (∑ a ∈ cy, (s a).card) + ∑ a ∈ tree, (s a).card ≤ mass s := by
    rw [←sum_union d]
    exact sum_le_sum_of_subset (subset_univ _)
  have := card_pos.mpr has
  have := quadratic_extra q s b cy tree pick quadratic
  omega

theorem M4_strict (ne : ∀ a, (s a).Nonempty) (d : Disjoint cy tree)
    (gap : overhead q s b cy tree < 2 * mass s - 1)
    {r T : ℕ} (multi : 2 ≤ r)
    (lower : mass s + low (mass s) (value q s) + (2 * mass s - 1) * (r - 1) ≤ T) :
    total q s b cy tree < T := by
  rw [total_eq _ _ _ _ _ ne d]
  have h := Nat.le_mul_of_pos_right (2 * mass s - 1) (show 0 < r-1 by omega)
  omega

theorem M4 (ne : ∀ a, (s a).Nonempty) (d : Disjoint cy tree)
    (gap : overhead q s b cy tree < 2 * mass s - 1)
    {r T : ℕ} (pos : 1 ≤ r)
    (lower : mass s + low (mass s) (value q s) + (2 * mass s - 1) * (r - 1) ≤ T)
    (best : T ≤ total q s b cy tree) : r = 1 := by
  by_contra! h
  exact best.not_gt (M4_strict q s b cy tree ne d gap (by omega : 2 ≤ r) lower)
end FnOpt119
#print axioms FnOpt119.overhead_empty
#print axioms FnOpt119.total_eq
#print axioms FnOpt119.no_cycle_gap
#print axioms FnOpt119.quadratic_extra
#print axioms FnOpt119.quadratic_gap
#print axioms FnOpt119.M4_strict
#print axioms FnOpt119.M4
