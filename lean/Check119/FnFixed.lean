import Check119.PathPoly
import Mathlib.Topology.Order.IntermediateValue
namespace Fn119
open Set Function

theorem fixed1 (f : ℝ → ℝ) (h : Continuous f) (l r : ℝ) (b : ∀ x, f x ∈ Icc l r) :
    ∃ x, f x = x := by
  obtain ⟨x,_,e⟩ := intermediate_value_Icc' ((b l).1.trans (b l).2)
    (h.sub continuous_id).continuousOn (show (0:ℝ) ∈ Icc (f r-r) (f l-l) from
      ⟨sub_nonpos.mpr (b r).2,sub_nonneg.mpr (b l).1⟩)
  exact ⟨x,sub_eq_zero.mp e⟩

variable {V : Type}
theorem fixed (s : Finset V) (p : V → V) (f : V → ℝ → ℝ)
    (h : ∀ v, Continuous (f v)) (b : ∀ v, ∃ l r, ∀ x, f v x ∈ Icc l r) :
    ∃ x : V → ℝ, ∀ i ∈ s, x i = f i (x (p i)) := by
  classical
  induction s using Finset.induction_on generalizing p f with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,good⟩ : ∃ g : ℝ → ℝ, Continuous g ∧
        ∀ x : V → ℝ, g (x (p i)) = f i ((update x i (g (x (p i)))) (p i)) := by
      by_cases t : p i = i
      · obtain ⟨l,r,m⟩ := b i
        obtain ⟨z,hz⟩ := fixed1 _ (h i) l r m
        exact ⟨fun _ => z,continuous_const,by intro x;rw [t,update_self,hz]⟩
      exact ⟨f i,h i,by simp [t]⟩
    let q v := if p v = i then p i else p v
    let a v := if p v = i then f v ∘ g else f v
    obtain ⟨x,hx⟩ := ih q a (by
      intro v;unfold a;split
      · exact (h v).comp hg
      exact h v) (by
      intro v
      obtain ⟨l,r,m⟩ := b v
      exact ⟨l,r,fun z => by unfold a;split <;> exact m _⟩)
    refine ⟨update x i (g (x (p i))), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hh
    · rw [update_self];exact good x
    have ne : j ≠ i := by rintro rfl;contradiction
    rw [update_of_ne ne,hx j hh]
    by_cases t : p j = i
    · unfold a q;rw [if_pos t,if_pos t,t,update_self];rfl
    · unfold a q;rw [if_neg t,if_neg t,update_of_ne t]
end Fn119
#print axioms Fn119.fixed
