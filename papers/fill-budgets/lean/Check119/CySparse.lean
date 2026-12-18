import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Basic
namespace Cycle119
open Polynomial Finset
noncomputable section

theorem interlace (p : ℝ[X]) (h : derivative p ≠ 0) (s : Finset ℝ)
    (pos : ∀ x ∈ s, 0 < x) (zero : ∀ x ∈ s, p.eval x = 0) :
    ∃ u : Finset ℝ, (∀ x ∈ u, 0 < x) ∧ (∀ x ∈ u, (derivative p).eval x = 0) ∧
      s.card ≤ u.card + 1 := by
  let u := (derivative p).roots.toFinset.filter (0 < ·)
  refine ⟨u,fun _ hx => (mem_filter.mp hx).2,fun x hx => ?_,?_⟩
  · exact (mem_roots h).mp (Multiset.mem_toFinset.mp (mem_filter.mp hx).1)
  apply le_trans _ (Nat.add_le_add_right (card_le_card (sdiff_subset (s:=u) (t:=s))) 1)
  apply card_le_diff_of_interleaved
  intro x hx y hy lt _
  obtain ⟨z,hz1,hz2⟩ := exists_deriv_eq_zero lt p.continuousOn ((zero x hx).trans (zero y hy).symm)
  refine ⟨z,mem_filter.mpr ⟨?_,(pos x hx).trans hz1.1⟩,hz1⟩
  rwa [Multiset.mem_toFinset,mem_roots h,IsRoot,← p.deriv]

theorem sparse_real (p : ℝ[X]) (hp : p ≠ 0) (s : Finset ℝ)
    (pos : ∀ x ∈ s, 0 < x) (zero : ∀ x ∈ s, p.eval x = 0) :
    s.card < p.support.card := by
  by_cases c : p.coeff 0 = 0
  · have e : p.divX * X = p := by simpa [c] using p.divX_mul_X_add
    have q : p.divX ≠ 0 := fun he => hp (by rw [← e,he,zero_mul])
    have less : p.divX.natDegree < p.natDegree := by
      have a := natDegree_mul_X q
      rw [e] at a
      omega
    have h (x : ℝ) (hx : x ∈ s) : p.divX.eval x = 0 := by
      have z := zero x hx
      rw [← e, eval_mul,eval_X] at z
      exact (mul_eq_zero.mp z).resolve_right (pos x hx).ne'
    apply (sparse_real p.divX q s pos h).trans_le
    apply card_le_card_of_injOn Nat.succ _ Nat.succ_injective.injOn
    intro i hi
    exact mem_support_iff.mpr (by simpa only [coeff_divX] using mem_support_iff.mp hi)
  by_cases a : derivative p = 0
  · have hs : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have z := zero x hx
      rw [eq_C_of_derivative_eq_zero a,eval_C] at z
      exact c z
    rw [hs,card_empty]
    exact Nat.pos_of_ne_zero (mt card_support_eq_zero.mp hp)
  have less : (derivative p).natDegree < p.natDegree := by
    have e := degree_derivative_lt hp
    rw [degree_eq_natDegree a,degree_eq_natDegree hp] at e
    exact_mod_cast e
  obtain ⟨u,b,d,le⟩ := interlace p a s pos zero
  have k := sparse_real (derivative p) a u b d
  have drop : (derivative p).support.card ≤ (p.support.erase 0).card := by
    apply card_le_card_of_injOn Nat.succ _ Nat.succ_injective.injOn
    intro i hi
    have f := mem_support_iff.mp hi
    rw [coeff_derivative] at f
    exact mem_erase.mpr ⟨Nat.succ_ne_zero _,mem_support_iff.mpr (left_ne_zero_of_mul f)⟩
  have e := card_erase_add_one (mem_support_iff.mpr c)
  omega
termination_by p.natDegree
decreasing_by all_goals exact less

def component (L : ℂ →ₗ[ℝ] ℝ) (p : ℂ[X]) : ℝ[X] :=
  p.sum fun i c => C (L c) * X^i

theorem component_coeff (L : ℂ →ₗ[ℝ] ℝ) (p : ℂ[X]) (i : ℕ) :
    (component L p).coeff i = L (p.coeff i) := by
  rw [component,coeff_sum]
  simp only [Polynomial.sum,coeff_C_mul_X_pow]
  by_cases h : i ∈ p.support
  · simp [h]
  simp [h,notMem_support_iff.mp h]

theorem component_eval (L : ℂ →ₗ[ℝ] ℝ) (p : ℂ[X]) (x : ℝ) :
    (component L p).eval x = L (p.eval (x:ℂ)) := by
  rw [component,eval_eq_sum (p:=p),Polynomial.sum,Polynomial.sum,map_sum]
  rw [eval_finset_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm (p.coeff i),←Complex.ofReal_pow,
    ←Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

theorem sparse_complex (p : ℂ[X]) (hp : p ≠ 0) (s : Finset ℝ)
    (pos : ∀ x ∈ s, 0 < x) (zero : ∀ x ∈ s,p.eval (x:ℂ) = 0) :
    s.card < p.support.card := by
  obtain ⟨L,hL⟩ : ∃ L : ℂ →ₗ[ℝ] ℝ, component L p ≠ 0 := by
    by_contra! h
    apply hp
    ext i
    have b (L) := component_coeff L p i
    simp_rw [h,coeff_zero] at b
    exact Complex.ext (b Complex.reLm).symm (b Complex.imLm).symm
  apply (sparse_real (component L p) hL s pos (fun x hx => by
    rw [component_eval,zero x hx,map_zero])).trans_le
  apply card_le_card
  intro i hi
  apply mem_support_iff.mpr
  intro e
  apply mem_support_iff.mp hi
  rw [component_coeff,e,map_zero]

theorem sparse (p : ℂ[X]) (hp : p ≠ 0) (s : Finset ℚ)
    (pos : ∀ x ∈ s, 0 < x) (zero : ∀ x ∈ s,p.eval (x:ℂ) = 0) :
    s.card ≤ p.support.card - 1 := by
  let e : ℚ ↪ ℝ := ⟨Rat.cast,Rat.cast_injective⟩
  have q := sparse_complex p hp (s.map e) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change (0:ℝ) < (y:ℝ)
    exact_mod_cast pos y hy) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change p.eval ((y:ℝ):ℂ) = 0
    simpa using zero y hy)
  rw [card_map] at q
  omega
end
end Cycle119
#print axioms Cycle119.interlace
#print axioms Cycle119.sparse_real
#print axioms Cycle119.component_coeff
#print axioms Cycle119.component_eval
#print axioms Cycle119.sparse_complex
#print axioms Cycle119.sparse
