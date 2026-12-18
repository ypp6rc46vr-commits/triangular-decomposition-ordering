import Check119.CyProjection
namespace Cycle119
open Finset Polynomial
open scoped Classical
variable {n r : ℕ} [NeZero n]

def ceilQ (N r : ℕ) := (N + r - 1)/r

theorem ceil_le {N a : ℕ} (hr : 0 < r) : ceilQ N r ≤ a ↔ N ≤ a*r := by
  unfold ceilQ
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hr,Nat.succ_mul]
  omega

theorem ceiling {N a : ℕ} (hr : 0 < r) (h : a < N) : a/r < ceilQ N r := by
  rw [Nat.div_lt_iff_lt_mul hr]
  exact h.trans_le ((ceil_le hr).mp le_rfl)

theorem terms_le {K : Type} [Semiring K] (p : Polynomial K) :
    p.support.card ≤ p.natDegree+1 := by
  rw [← card_range (p.natDegree+1)]
  exact card_le_card fun i h => mem_range.mpr (Nat.lt_succ_of_le
    (le_natDegree_of_ne_zero (mem_support_iff.mp h)))

theorem cover_sum {I X : Type} [Fintype I] [Fintype X] (s : I → Finset X)
    (h : ∀ x, ∃ i, x ∈ s i) :
    Fintype.card X ≤ ∑ i,(s i).card := by
  have e : univ.biUnion s = univ := by ext x;simp [h x]
  exact (by rw [←card_univ,e] : Fintype.card X = (univ.biUnion s).card).trans_le card_biUnion_le

theorem average {I : Type} [Fintype I] (h : 0 < Fintype.card I) (f : I → ℕ)
    {N : ℕ} (low : N ≤ ∑ i,f i) :
    ceilQ N (Fintype.card I) ≤ univ.sup f := by
  apply (ceil_le h).mpr
  apply low.trans
  rw [mul_comm,← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun i hi => le_sup hi)

def RootBound := ∀ p : Polynomial ℂ, p ≠ 0 → ∀ s : Finset ℚ, (∀ x ∈ s,0<x) →
    (∀ x ∈ s,p.eval (x:ℂ)=0) → s.card ≤ p.support.card-1

theorem single (bound : RootBound) (s : Finset (Point n)) (j : Fin n)
    (p : Polynomial ℂ) (hp : p ≠ 0) (van : ∀ x ∈ s,p.eval (x.val j) = 0) :
    s.card < p.support.card ∧ s.card ≤ p.natDegree := by
  have l := bound p hp (s.image (coord j)) (by
    intro x h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact grid_pos _) (by
    intro x h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    rw [coord_cast];exact van _ hu)
  rw [card_image_of_injective _ (coord_inj j)] at l
  have a : 0 < p.support.card := card_pos.mpr (support_nonempty.mpr hp)
  have := terms_le p
  omega

theorem bounds (bound : RootBound) {I : Type} [Fintype I] (s : I → Finset (Point n))
    (cover : ∀ x, ∃ i, x ∈ s i) (j : I → Fin n) (p : I → Polynomial ℂ)
    (hp : ∀ i,p i ≠ 0) (van : ∀ i,∀ x ∈ s i,(p i).eval (x.val (j i)) = 0) :
    let N := 2^n
    let r := Fintype.card I
    0 < r ∧ N ≤ ∑ i,(p i).natDegree ∧
    N ≤ (∑ i, ((p i).support.card-1)) ∧ N+r ≤ (∑ i,(p i).support.card) ∧
    ceilQ N r ≤ univ.sup (fun i => (p i).natDegree) ∧
    1+ceilQ N r ≤ univ.sup (fun i => (p i).support.card) := by
  intro N r
  have lo := cover_sum s cover
  rw [size] at lo
  have hr : 0 < r := by
    by_contra! bad
    haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad)
    simp at lo
  have a (i) := single bound (s i) (j i) (p i) (hp i) (van i)
  have d := lo.trans (sum_le_sum (fun i _ => (a i).2))
  have e : N ≤ ∑ i, ((p i).support.card-1) :=
    lo.trans (sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (a i).1))
  have k : N+r ≤ ∑ i,(p i).support.card := by
    have v := sum_le_sum (s:=univ) (fun i _ => (show (s i).card+1 ≤ (p i).support.card from (a i).1))
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at v
    exact (Nat.add_le_add_right lo _).trans v
  refine ⟨hr,d,e,k,average hr _ d,?_⟩
  have m := average hr (fun i => (s i).card) lo
  obtain ⟨i,_,eq⟩ := sup_mem_of_nonempty (f:=fun i => (s i).card)
    (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hr))
  rw [←eq] at m
  change ceilQ N r ≤ (s i).card at m
  exact (show 1+ceilQ N r ≤ (p i).support.card by have := (a i).1;omega).trans (le_sup (f:=fun i => (p i).support.card) (mem_univ i))
end Cycle119
#print axioms Cycle119.single
#print axioms Cycle119.bounds
