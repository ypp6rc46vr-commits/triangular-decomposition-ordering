import Check119.CyCover
namespace Cycle119
open Finset
open scoped Classical
variable {r n : ℕ} [NeZero n]

theorem split (j : Fin n) (hr : 0 < r) (hr' : r ≤ 2^n) :
    ∃ s : Fin r → Finset (Point n), (∀ i, (s i).Nonempty) ∧ (∀ x, ∃! i, x ∈ s i) ∧
      (∑ i, (s i).card) = 2^n ∧ univ.sup (fun i => (s i).card) = ceilQ (2^n) r := by
  let f : Point n → Fin r := fun x => ⟨(number j x).val % r,Nat.mod_lt _ hr⟩
  let s := fun i => univ.filter (fun x => f x = i)
  have eq (i) (x) : x ∈ s i ↔ f x = i := by simp [s]
  have h : (∑ i, (s i).card) = 2^n := by
    have a := card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ) (fun _ _ => mem_univ _)
    rw [card_univ,size] at a
    exact a.symm
  refine ⟨s,?_,fun x => ⟨f x,(eq _ x).mpr rfl,fun i hi => ((eq i x).mp hi).symm⟩,h,?_⟩
  · intro i
    refine ⟨(number j).symm ⟨i.val,i.isLt.trans_le hr'⟩,(eq _ _).mpr ?_⟩
    apply Fin.ext
    simp [f,Nat.mod_eq_of_lt i.isLt]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [←card_range (ceilQ (2^n) r)]
      apply card_le_card_of_injOn (fun x => (number j x).val / r)
      · exact fun x _ => mem_range.mpr (ceiling hr (number j x).isLt)
      · intro x hx y hy d
        apply (number j).injective
        apply Fin.ext
        have m : (number j x).val % r = (number j y).val % r :=
          congrArg Fin.val (((eq i x).mp hx).trans ((eq i y).mp hy).symm)
        simpa only [Nat.mod_add_div] using congrArg₂ (· + ·) m (congrArg (r * ·) d)
    · have a := average (I:=Fin r) (by simpa using hr) (fun i => (s i).card) h.ge
      simpa using a
end Cycle119
#print axioms Cycle119.split
