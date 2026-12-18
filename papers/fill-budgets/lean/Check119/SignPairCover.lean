import Check119.CySparse
import Check119.OrbitVCover
namespace SignPair
open Polynomial Finset
open scoped Classical

theorem realSparse (p : ℂ[X]) (hp : p≠0) (s : Finset ℝ)
    (h : ∀ x∈s,p.eval (x:ℂ)=0) : s.card<2*p.support.card := by
  let l := s.filter (·<0)
  let r := s.filter (0<·)
  let q := p.comp (C (-1)*X)
  have supp : q.support=p.support := by
    ext i
    simp only [mem_support_iff,q,comp_C_mul_X_coeff]
    simp
  have ne : q≠0 := fun e => hp (card_support_eq_zero.mp (by rw [← supp,e];simp))
  have a := Cycle119.sparse_complex p hp r (fun _ hx => (mem_filter.mp hx).2)
    (fun x hx => h x (mem_filter.mp hx).1)
  have b := Cycle119.sparse_complex q ne (l.image Neg.neg) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact neg_pos.mpr (mem_filter.mp hy).2) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa [q,eval_comp] using h y (mem_filter.mp hy).1)
  rw [supp,card_image_of_injective _ neg_injective] at b
  have e : s⊆insert 0 (l∪r) := by
    intro x hx
    rcases lt_trichotomy x 0 with z|z|z
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,z⟩))
    · simp [z]
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,z⟩))
  have c := (card_le_card e).trans (card_insert_le 0 _)
  have d := card_union_le l r
  omega

-- Common prefix. Index these polynomials by distinct original equations for shared costs.
theorem shared {I : Type} (L : Finset I) (p : I → ℂ[X]) (s : Finset ℝ)
    (cover : ∀ x∈s,∃ i∈L,p i≠0 ∧ (p i).eval (x:ℂ)=0) :
    s.card≤2*∑ i∈L,(p i).support.card := by
  let Z := fun i => s.filter fun x : ℝ => p i≠0 ∧ (p i).eval (x:ℂ)=0
  have e : s⊆L.biUnion Z := by
    intro x hx
    obtain ⟨i,hi,eq⟩ := cover x hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,eq⟩⟩
  rw [mul_sum]
  apply (card_le_card e).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i hi
  by_cases h : p i=0
  · simp [Z,h]
  exact (realSparse _ h _ fun _ hx => (mem_filter.mp hx).2.2).le

-- Orders may vary between branches. The first-coordinate fibers have a uniform cap.
theorem mixed {I X : Type} (L : Finset I) (s : Finset X) (A : I → Finset X)
    (v : I → X → ℝ) (p : I → ℂ[X]) (cap : ℕ)
    (cover : s⊆L.biUnion A)
    (valid : ∀ i∈L,p i≠0 ∧ ∀ x∈A i,0<v i x ∧ (p i).eval (v i x:ℂ)=0)
    (size : ∀ i∈L,∀ y,((A i).filter (fun x => v i x=y)).card≤cap) :
    s.card≤(∑ i∈L,(p i).natDegree)*cap ∧
    s.card+L.card*cap≤(∑ i∈L,(p i).support.card)*cap := by
  let B := fun i => (A i).image (v i)
  have major : s.card≤(∑ i∈L,(B i).card)*cap := by
    rw [sum_mul]
    apply ((card_le_card cover).trans card_biUnion_le).trans
    apply sum_le_sum
    intro i hi
    have w := sum_card_fiberwise_eq_card_filter (A i) (B i) (v i)
    rw [filter_true_of_mem (fun x hx => mem_image_of_mem (v i) hx)] at w
    rw [← w]
    simpa using sum_le_sum (s:=B i) fun y _ => size i hi y
  have good (i : I) (hi : i∈L) (y : ℝ) (hy : y∈B i) :
      0<y ∧ (p i).eval (y:ℂ)=0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (valid i hi).2 _ hx
  constructor
  · apply major.trans
    apply Nat.mul_le_mul_right
    apply sum_le_sum
    intro i hi
    have sub : (B i).image Complex.ofReal⊆(p i).roots.toFinset := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((mem_roots (valid i hi).1).mpr (good i hi y hy).2)
    rw [← card_image_of_injective _ Complex.ofReal_injective]
    exact (card_le_card sub).trans (Multiset.toFinset_card_le _ |>.trans (card_roots' _))
  apply (Nat.add_le_add_right major _).trans
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  have l := sum_le_sum (s:=L) fun i hi =>
    (show (B i).card+1≤(p i).support.card from Cycle119.sparse_complex (p i) (valid i hi).1
      (B i) (fun y hy => (good i hi y hy).1) (fun y hy => (good i hi y hy).2))
  simpa [sum_add_distrib] using l
end SignPair
