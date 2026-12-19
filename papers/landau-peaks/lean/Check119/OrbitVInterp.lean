import Check119.OrbitVCover
namespace Orbit119
open Finset Polynomial
noncomputable section
variable {I J R K : Type} [Field K]

theorem selector (s : Finset (J → K)) (x : J → K) (hx : x ∉ s) :
    ∃ p : MvPolynomial J K, MvPolynomial.eval x p=1 ∧ ∀ y ∈ s,MvPolynomial.eval y p=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert y s _ ih =>
    simp only [mem_insert,not_or] at hx
    obtain ⟨p,px,ps⟩ := ih hx.2
    obtain ⟨j,h⟩ := Function.ne_iff.mp hx.1
    refine ⟨p*((MvPolynomial.X j-MvPolynomial.C (y j))*MvPolynomial.C (x j-y j)⁻¹),?_,?_⟩
    · simp [px,sub_ne_zero.mpr h]
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · simp
    simp [ps _ m]

theorem interp (s : Finset (J → K)) (f : (J → K) → K) :
    ∃ p : MvPolynomial J K, ∀ x ∈ s,MvPolynomial.eval x p=f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨p,ps⟩ := ih
    obtain ⟨q,qx,qs⟩ := selector s x hx
    refine ⟨p+MvPolynomial.C (f x-MvPolynomial.eval x p)*q,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|m
    · simp [qx]
    simp [qs _ m,ps _ m]

theorem realizeFibers (s : Finset (J → K)) (n : ℕ) (P : (J → K) → K[X])
    (hp : ∀ x ∈ s,(P x).Monic ∧ (P x).natDegree=n) :
    ∃ q : Polynomial (MvPolynomial J K), q.Monic ∧ q.natDegree=n ∧
      ∀ x ∈ s,q.map (MvPolynomial.eval x)=P x := by
  have e (j : ℕ) := interp s (fun x => (P x).coeff j)
  let c := fun j => Classical.choose (e j)
  obtain ⟨a,b⟩ := lift_spec n c
  exact ⟨_,a,b,fun x h => lift_map n c _ _ (hp x h).1 (hp x h).2
    (fun j => Classical.choose_spec (e j) x h)⟩

variable [DecidableEq K]
theorem padRoots (s : Finset K) (n : ℕ) (hs : s.Nonempty) (le : s.card ≤ n) :
    ∃ p : K[X],p.Monic ∧ p.natDegree=n ∧ ∀ y,p.eval y=0 ↔ y ∈ s := by
  obtain ⟨x,hx⟩ := hs
  let q : K[X] := ∏ z ∈ s,(X-C z)
  have m : q.Monic := monic_prod_X_sub_C (fun z => z) s
  have w : q.natDegree=s.card := natDegree_finset_prod_X_sub_C_eq_card s (fun z => z)
  have r : (X-C x).Monic := monic_X_sub_C x
  refine ⟨q*(X-C x)^(n-s.card),m.mul (r.pow _),?_,?_⟩
  · rw [natDegree_mul m.ne_zero (r.pow _).ne_zero,natDegree_pow,natDegree_X_sub_C,w,mul_one];omega
  intro y
  have e : q.eval y=0 ↔ y ∈ s := by simp [q,eval_prod,prod_eq_zero_iff,sub_eq_zero]
  rw [eval_mul,mul_eq_zero,e]
  refine or_iff_left_of_imp ?_
  intro h
  by_contra hy
  have ne : y≠x := by intro t;subst y;contradiction
  simp [eval_pow, pow_ne_zero _ (sub_ne_zero.mpr ne)] at h
end
end Orbit119
#print axioms Orbit119.interp
#print axioms Orbit119.realizeFibers
#print axioms Orbit119.padRoots
