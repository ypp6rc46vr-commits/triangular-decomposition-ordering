import Check119.CyInter
import Check119.CyPartition
namespace Cycle119
open Finset Polynomial
open scoped Classical
variable {r n : ℕ} [NeZero n]

def Chain (j : Fin n) (p : Polynomial ℚ) (h : Fin n → Polynomial ℚ) (y : Fin n → ℂ) :=
  (p.map (algebraMap ℚ ℂ)).eval (y j) = 0 ∧
  ∀ i, i ≠ j → y i = ((h i).map (algebraMap ℚ ℂ)).eval (y j)

theorem C (j : Fin n) (hr : 0 < r) (hr' : r ≤ 2^n) :
    ∃ p : Fin r → Polynomial ℚ, ∃ h : Fin r → Fin n → Polynomial ℚ,
      (∀ i, (p i).Monic ∧ (p i).Separable ∧ (∀ k, (h i k).degree < ↑(p i).natDegree) ∧
        ∃ y, Chain j (p i) (h i) y) ∧
      (∀ y i, Chain j (p i) (h i) y → Solves y) ∧
      (∀ y, Solves y → ∃! i, Chain j (p i) (h i) y) ∧
      (∑ i,(p i).natDegree) = 2^n ∧ (∑ i,((p i).support.card-1)) = 2^n ∧
      (∑ i,(p i).support.card) = 2^n+r ∧
      univ.sup (fun i => (p i).natDegree) = ceilQ (2^n) r ∧
      univ.sup (fun i => (p i).support.card) = 1+ceilQ (2^n) r := by
  obtain ⟨s,ne,part,total,mx⟩ := split j hr hr'
  choose p h a b deg sz interp iff' using fun i => interpolate_group (s i) (ne i) j
  refine ⟨p,h,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := ne i
    exact ⟨a i,b i,by rw [deg];exact interp i,x.val,(iff' i _).mpr ⟨x,hx,rfl⟩⟩
  · intro y i m
    obtain ⟨x,_,rfl⟩ := (iff' i y).mp m
    exact x.property
  · intro y hy
    obtain ⟨i,hi,u⟩ := part ⟨y,hy⟩
    refine ⟨i,(iff' i y).mpr ⟨⟨y,hy⟩,hi,rfl⟩,fun k hk => u k ?_⟩
    obtain ⟨x,m,e⟩ := (iff' k y).mp hk
    rwa [← (show x = (⟨y,hy⟩ : Point n) from Subtype.ext e)]
  · simp only [deg,sz,Nat.add_sub_cancel,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one,total,mx,true_and]
    rw [←mx,add_comm 1]
    apply le_antisymm
    · exact Finset.sup_le fun i hi =>
        Nat.add_le_add_right (le_sup (f:=fun i => (s i).card) hi) 1
    · haveI : NeZero r := ⟨hr.ne'⟩
      obtain ⟨i,hi,eq⟩ := sup_mem_of_nonempty (f:=fun i => (s i).card) univ_nonempty
      rw [←eq]
      exact le_sup (f:=fun i => (s i).card+1) hi
end Cycle119
#print axioms Cycle119.C
