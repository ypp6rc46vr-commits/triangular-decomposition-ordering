import Check119.OrbitVTable
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
namespace Orbit119
open Finset Polynomial
noncomputable section
variable {I R K : Type} [DecidableEq I] [Field K] [DecidableEq K]
abbrev Layer (A : Finset I) (K : Type) [Field K] := Polynomial (MvPolynomial A K)
def spec {A : Finset I} (p : Layer A K) (x : I → K) : K[X] :=
  p.map (MvPolynomial.eval fun i : A => x i)

def Match (A : Finset I) (x y : I → K) := ∀ j ∈ A, x j=y j

omit [DecidableEq I] [DecidableEq K] in
theorem spec_match {A : Finset I} {x y : I → K} (e : Match A x y) (p : Layer A K) :
    spec p x = spec p y := by
  unfold spec
  rw [show (fun i : A => x i)=(fun i : A => y i) by funext i; exact e i i.property]

def Covers (s : Finset R) (T : R → I → K) {A : Finset I} (i : I)
    (L : Finset (Layer A K)) := ∀ y ∈ s, ∃ p ∈ L,
      spec p (T y) ≠ 0 ∧ (spec p (T y)).eval (T y i) = 0

omit [DecidableEq I] in
theorem coverBound (s : Finset R) (T : R → I → K) {A : Finset I} (i : I)
    (L : Finset (Layer A K)) (h : Covers s T i L) :
    width s T A i ≤ ∑ p ∈ L,p.natDegree := by
  apply Finset.sup_le
  intro x _
  let roots := fun p : Layer A K => (spec p (T x)).roots.toFinset
  have sub : values s T A x i ⊆ L.biUnion roots := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨m,e⟩ := mem_filter.mp hy
    obtain ⟨p,hp,n,r⟩ := h y m
    rw [spec_match (A:=A) (x:=T y) (y:=T x) e] at n r
    exact mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr ((mem_roots n).mpr r)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun p _ => ?_))
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem coverPeak (s : Finset R) (T : R → I → K) (A : Finset I) (l : List I) (D : ℕ)
    (h : ∀ (B : Finset I) (i : I), (∃ u v, l=u++i::v ∧ B=A∪u.toFinset) →
      ∃ L : Finset (Layer B K), Covers s T i L ∧ ∑ p ∈ L,p.natDegree ≤ D) :
    peak (width s T) A l ≤ D := by
  induction l generalizing A with
  | nil => exact zero_le _
  | cons i l ih =>
    obtain ⟨L,c,e⟩ := h A i ⟨[],l,rfl,by simp⟩
    rw [peak]
    refine max_le ((coverBound s T i L c).trans e) (ih _ ?_)
    rintro B j ⟨u,v,h₁,h₂⟩
    apply h B j
    exact ⟨i::u,v,by simp [h₁],by simp [h₂,union_insert,insert_union]⟩

section lift
variable {D : Type} [CommRing D] [Nontrivial D]
def liftMonic (n : ℕ) (c : ℕ → D) : D[X] :=
  ∑ j ∈ range (n+1),monomial j (if j=n then 1 else c j)
theorem lift_spec (n : ℕ) (c : ℕ → D) :
    (liftMonic n c).Monic ∧ (liftMonic n c).natDegree=n := by
  have h : (liftMonic n c).coeff n=1 := by
    simp [liftMonic,finset_sum_coeff,coeff_monomial]
  have le : (liftMonic n c).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun _ hj =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ le h,le_antisymm le (le_natDegree_of_ne_zero (by rw [h];simp))⟩

omit [DecidableEq K] [Nontrivial D] in
theorem lift_map (n : ℕ) (c : ℕ → D) (f : D →+* K) (p : K[X]) (h : p.Monic)
    (e : p.natDegree=n) (hc : ∀ j,f (c j)=p.coeff j) : (liftMonic n c).map f=p := by
  calc
    _ = ∑ j ∈ range (n+1),C (p.coeff j)*X^j := by
      rw [liftMonic,Polynomial.map_sum]
      apply sum_congr rfl
      intro j _
      rw [map_monomial,C_mul_X_pow_eq_monomial]
      split
      · subst j
        rw [map_one,←e,h.coeff_natDegree]
      rw [hc]
    _ = p := (as_sum_range_C_mul_X_pow' p (by omega)).symm
end lift
end
end Orbit119
#print axioms Orbit119.spec_match
#print axioms Orbit119.coverBound
#print axioms Orbit119.coverPeak
#print axioms Orbit119.lift_spec
#print axioms Orbit119.lift_map
