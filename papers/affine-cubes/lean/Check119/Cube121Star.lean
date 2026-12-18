import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
namespace Cube121
open Finset
variable {I : Type} [DecidableEq I]

theorem delta (c : ℂ) (s : Finset I) :
    (∑ t∈s.powerset,(-1:ℂ)^t.card*c) = if s=∅ then c else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,if_neg (insert_nonempty _ _).ne_empty]
    have e (t : Finset I) (ht : t∈s.powerset) :
        (-1:ℂ)^(insert i t).card*c= -((-1:ℂ)^t.card*c) := by
      rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp ht h)),pow_succ]
      ring
    rw [sum_congr rfl e,sum_neg_distrib,add_neg_cancel]

-- On {0,2} absorb 2^(total degree) in each monomial's coefficient.
theorem grid (c : ℂ) (f : Finset I → ℂ)
    (data : ∀ s : Finset I,(∑ t∈s.powerset,f t)=if s=∅ then c else 0)
    (s : Finset I) : f s=(-1:ℂ)^s.card*c := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  have h := (data s).trans (delta c s).symm
  have m : s∈s.powerset := mem_powerset.mpr (Subset.refl s)
  rw [← sum_erase_add _ _ m,← sum_erase_add _ (fun t => (-1:ℂ)^t.card*c) m] at h
  have eq := sum_congr (rfl : s.powerset.erase s=s.powerset.erase s) fun t ht =>
    ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp ht).2,(mem_erase.mp ht).1⟩)
  rw [eq] at h
  exact add_left_cancel h

theorem dense [Fintype I] {J : Type} (M : Finset J) (support : J → Finset I)
    (c : ℂ) (hc : c≠0) (f : Finset I → ℂ)
    (absent : ∀ t,t∉M.image support → f t=0)
    (data : ∀ s : Finset I,(∑ t∈s.powerset,f t)=if s=∅ then c else 0) :
    2^Fintype.card I≤M.card := by
  have inc : (univ : Finset I).powerset⊆M.image support := by
    intro s _
    by_contra e
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc)
      ((grid c f data s).symm.trans (absent s e))
  simpa using (card_le_card inc).trans card_image_le

theorem uniqueBranch (d t n : ℕ) (budget : d+t≤3) (zeroFiber : 3≤d)
    (others : n≤t) : n=0 := by omega

theorem filterModel {s y : ℚ} (hs : s=1 ∨ s= -1) (hy : y=0 ∨ y=2 ∨ y= -2) :
    (2*s+y≠0 ↔ y=0 ∨ y=2*s) := by
  rcases hs with rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> norm_num

theorem pure {a b : ℕ} (ne : a≠b) (q : ℕ → ℂ)
    (monomial : ∃ j,∀ k,k≠j → q k=0) : q a*q b=0 := by
  obtain ⟨j,h⟩ := monomial
  by_cases e : a=j
  · rw [h b (by omega),mul_zero]
  rw [h a e,zero_mul]
end Cube121
