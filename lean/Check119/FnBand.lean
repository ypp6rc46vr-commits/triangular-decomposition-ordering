import Check119.FnFixed
namespace Fn119
open Set Polynomial
structure Band (P : ℝ[X]) (t : ℝ → ℝ) (a b : ℝ) where
  cont : Continuous t
  lo : Fin P.natDegree → ℝ
  hi : Fin P.natDegree → ℝ
  valid : ∀ i, a ≤ lo i ∧ lo i < hi i ∧ hi i ≤ b
  apart : ∀ i j, i < j → hi i ≤ lo j
  cross : ∀ i x, (P.eval (lo i) < t x ∧ t x < P.eval (hi i)) ∨
    (P.eval (hi i) < t x ∧ t x < P.eval (lo i))

variable {P : ℝ[X]} {t : ℝ → ℝ} {a b : ℝ} (B : Band P t a b)

theorem Band.unique_index {i j} {y : ℝ} (u : y ∈ Ioo (B.lo i) (B.hi i))
    (v : y ∈ Ioo (B.lo j) (B.hi j)) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((B.apart i j h).not_gt (v.1.trans u.2))
  · exact h
  · exact False.elim ((B.apart j i h).not_gt (u.1.trans v.2))

theorem Band.inverse :
    ∃ g : Fin P.natDegree → ℝ → ℝ, ∀ i, Continuous (g i) ∧
      ∀ x, g i x ∈ Ioo (B.lo i) (B.hi i) ∧ P.eval (g i x) = t x := by
  classical
  have strict (i x y) (m : y ∈ Icc (B.lo i) (B.hi i)) (e : P.eval y = t x) :
      y ∈ Ioo (B.lo i) (B.hi i) := by
    have c := B.cross i x
    exact ⟨m.1.lt_of_ne (by rintro rfl;rcases c with c|c <;> linarith),
      m.2.lt_of_ne (by rintro rfl;rcases c with c|c <;> linarith)⟩
  have exists' (i x) : ∃ y ∈ Ioo (B.lo i) (B.hi i), P.eval y = t x := by
    obtain ⟨y,m,e⟩ : t x ∈ (fun z => P.eval z) '' Icc (B.lo i) (B.hi i) := by
      rcases B.cross i x with h|h
      · exact intermediate_value_Icc (B.valid i).2.1.le P.continuous.continuousOn ⟨h.1.le,h.2.le⟩
      · exact intermediate_value_Icc' (B.valid i).2.1.le P.continuous.continuousOn ⟨h.1.le,h.2.le⟩
    exact ⟨y,strict i x y m e,e⟩
  choose g hg eg using exists'
  have unique (i x y) (m : y ∈ Icc (B.lo i) (B.hi i)) (e : P.eval y = t x) : g i x = y := by
    let R := P - C (t x)
    have deg : R.natDegree = P.natDegree := natDegree_sub_C
    have nz : R ≠ 0 := by intro h; have := i.isLt;rw [h,natDegree_zero] at deg;omega
    have root (z) (h : P.eval z = t x) : z ∈ R.roots.toFinset := by
      rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
      simp [R,h]
    let s := Finset.univ.image (fun j => g j x)
    have eq : s = R.roots.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
        exact root _ (eg _ _)
      · unfold s
        rw [Finset.card_image_of_injective _ (show Function.Injective (fun j => g j x) by
          intro j k h;change g j x = g k x at h;exact B.unique_index (hg j x) (h.symm ▸ hg k x)),Finset.card_univ,Fintype.card_fin]
        exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg.le)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show y ∈ s from eq.symm ▸ root y e)
    rw [B.unique_index (strict i x _ m e) (hg j x)]
  refine ⟨g,fun i => ⟨?_,fun x => ⟨hg i x,eg i x⟩⟩⟩
  rw [continuous_iff_isClosed]
  intro s hs
  have eq : g i ⁻¹' s = t ⁻¹' ((fun z => P.eval z) '' (Icc (B.lo i) (B.hi i) ∩ s)) := by
    ext x
    constructor
    · exact fun h => ⟨g i x,⟨Ioo_subset_Icc_self (hg i x),h⟩,eg i x⟩
    · rintro ⟨z,⟨m,h⟩,e⟩
      change g i x ∈ s
      exact (unique i x z m e).symm ▸ h
  rw [eq]
  exact ((isCompact_Icc.inter_right hs).image P.continuous).isClosed.preimage B.cont
end Fn119
#print axioms Fn119.Band.inverse
