import Check119.CyCover
import Check119.CySparse
namespace Cycle119
open Finset Polynomial
open scoped Classical
variable {n r : ℕ} [NeZero n]
theorem B {I : Type} [Fintype I] (s : I → Finset (Point n))
    (cover : ∀ x, ∃ i, x ∈ s i) (j : I → Fin n) (p : I → Polynomial ℂ)
    (hp : ∀ i,p i ≠ 0) (van : ∀ i,∀ x ∈ s i,(p i).eval (x.val (j i)) = 0) :
    let N := 2^n
    let r := Fintype.card I
    0 < r ∧ N ≤ ∑ i,(p i).natDegree ∧
    N ≤ (∑ i, ((p i).support.card-1)) ∧ N+r ≤ (∑ i,(p i).support.card) ∧
    ceilQ N r ≤ univ.sup (fun i => (p i).natDegree) ∧
    1+ceilQ N r ≤ univ.sup (fun i => (p i).support.card) := by
  exact bounds sparse s cover j p hp van

theorem template {I : Type} [Fintype I] (p : I → Polynomial ℂ) (hp : ∀ i, p i ≠ 0)
    (h : ∀ x : Point n, ∃ i j, (p i).eval (x.val j) = 0) :
    2^n ≤ (∑ i, (p i).natDegree)*n ∧ 2^n ≤ (∑ i, ((p i).support.card-1))*n := by
  let s : I × Fin n → Finset (Point n) :=
    fun a => univ.filter fun x => (p a.1).eval (x.val a.2) = 0
  have b := B s (fun x => by
    obtain ⟨i,j,e⟩ := h x
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    Prod.snd (fun a => p a.1) (fun a => hp _) (fun _ _ m => (mem_filter.mp m).2)
  simpa [Fintype.sum_prod_type,sum_mul,mul_comm n] using And.intro b.2.1 b.2.2.1

end Cycle119
#print axioms Cycle119.B
#print axioms Cycle119.template
