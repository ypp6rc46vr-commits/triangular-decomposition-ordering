import Check119.SignPairCover
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
namespace DenseTerm126
open Finset Polynomial
open scoped Classical

-- N preceding labels in their original recurrence numbering, irrespective of order.
def Point (A : Finset ℤ) (x : ℤ → ℝ) (z : ℝ) : Prop :=
  (∀ i ∉ A, x i = 0) ∧
  ((∑ i ∈ A, x i) + z)^2 = 1 ∧
  ∀ i ∈ A, ((∑ j ∈ A, x j) + z - 2*(x i+x (i-1)+x (i-3)))^2 = 1

theorem point {A W : Finset ℤ} {r : ℤ} (e : W ⊆ A)
    (modu : ∀ i ∈ W, i % 4 = r) (s : ℝ) (ps : s^2 = 1) :
    Point A (fun i => if i ∈ W then s else 0) (s*(1-W.card)) := by
  have u : (∑ i ∈ A, if i ∈ W then s else 0) + s*(1-W.card) = s := by
    have f : A.filter (· ∈ W) = W := by ext i; simp; exact fun a => e a
    rw [← sum_filter,f,sum_const,nsmul_eq_mul];ring
  unfold Point
  rw [u]
  refine ⟨fun i hi => if_neg (fun g => hi (e g)), ps, fun i _ => ?_⟩
  simp only
  split_ifs <;> first | (ring_nf; nlinarith) | grind

theorem residue (S : Finset ℤ) : ∃ r : ℤ, ∃ U : Finset ℤ, U ⊆ S ∧
    (∀ i ∈ U, i%4 = r) ∧ S.card ≤ 4*U.card := by
  have e : ∀ i ∈ S, i%4 ∈ Icc (0:ℤ) 3 := by intro i _;rw [mem_Icc];omega
  by_cases hs : S.card = 0
  · exact ⟨0,∅, empty_subset _,by simp,by simp [hs]⟩
  obtain ⟨r,_,t⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=fun i => i%4) (n:=(S.card-1)/4) e (by
      rw [show (Icc (0:ℤ) 3).card = 4 by decide];omega)
  exact ⟨r,_,filter_subset _ _,fun _ g => (mem_filter.mp g).2,by omega⟩

theorem rangePoints (A R : Finset ℤ) : ∃ s : Finset ℝ,
    A.card ≤ R.card+4*((s.card+1)/2) ∧
    (∀ z ∈ s, ∃ x, Point A x z ∧ ∀ i ∈ R, x i = 0) := by
  obtain ⟨r,U,e,g,b⟩ := residue (A \ R)
  have d : A.card - R.card ≤ (A \ R).card := le_card_sdiff _ _
  let V := Icc (1-(U.card:ℤ)) ((U.card:ℤ)-1)
  refine ⟨V.image (fun i : ℤ => (i:ℝ)),?_,?_⟩
  · rw [card_image_of_injective _ Int.cast_injective]
    have t : V.card = (2*(U.card:ℤ)-1).toNat := by
      unfold V;rw [Int.card_Icc];congr 1;ring
    omega
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  unfold V at hj;rw [mem_Icc] at hj
  obtain ⟨W,u,hw⟩ := exists_subset_card_eq (s:=U)
    (show j.natAbs + 1 ≤ U.card by omega)
  let a : ℝ := if j < 0 then 1 else -1
  have eq : (j:ℝ) = a*(1-W.card) := by
    rw [hw]; unfold a;split
    · have t : (j.natAbs:ℤ) = -j := by omega
      have t' : (j.natAbs:ℝ) = -j := by simpa using congrArg (fun q : ℤ => (q:ℝ)) t
      push_cast;linarith
    · have t : (j.natAbs:ℤ) = j := by omega
      have t' : (j.natAbs:ℝ) = j := by simpa using congrArg (fun q : ℤ => (q:ℝ)) t
      push_cast;linarith
  rw [eq]
  refine ⟨_, point (fun i hi => (mem_sdiff.mp (e (u hi))).1)
    (fun i hi => g i (u hi)) a (by unfold a;split <;> norm_num),?_⟩
  exact fun i hi => if_neg (fun h => (mem_sdiff.mp (e (u h))).2 hi)

theorem linear {ι τ : Type} (A : Finset ℤ) (L : Finset ι) (p : ι → ℂ[X])
    (mixed : Finset τ) (label : τ → ℤ) (rest : ι → τ → (ℤ → ℝ) → ℂ[X])
    (cover : ∀ x z, Point A x z → ∃ i ∈ L,
       let Q := p i + ∑ j ∈ mixed, C (x (label j) : ℂ) * rest i j x
       Q ≠ 0 ∧ Q.eval (z:ℂ) = 0) :
    A.card ≤ 4*(mixed.card + ∑ i ∈ L, (p i).support.card) := by
  obtain ⟨s,b,h⟩ := rangePoints A (mixed.image label)
  have w : s.card ≤ 2*∑ i ∈ L, (p i).support.card := by
    apply SignPair.shared
    intro z hz
    obtain ⟨x,hx,e⟩ := h z hz
    obtain ⟨i,hi,c⟩ := cover x z hx
    have t : (∑ j ∈ mixed, C (x (label j) : ℂ) * rest i j x) = 0 :=
      sum_eq_zero (fun j hj => by simp [e (label j) (mem_image_of_mem label hj)])
    exact ⟨i,hi,by simpa [t] using c⟩
  have a := card_image_le (f:=label) (s:=mixed)
  omega
end DenseTerm126
