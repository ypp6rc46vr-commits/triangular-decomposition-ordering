import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Orbit119
open Polynomial
noncomputable section

theorem ratPow {i d : ℕ} (hi : 0 < i) {q : ℚ} (h : q^i=(2:ℚ)^d) : i ∣ d := by
  have nq : q≠0 := by
    rintro rfl
    rw [zero_pow hi.ne'] at h
    exact (pow_ne_zero d (by norm_num : (2:ℚ)≠0)) h.symm
  have e := congrArg (padicValRat 2) h
  have s : padicValRat 2 (2:ℚ)=1 := by simpa using (padicValRat.self (p:=2) (by decide))
  rw [padicValRat.pow nq,padicValRat.pow (by norm_num : (2:ℚ)≠0),s,mul_one] at e
  exact Int.natCast_dvd_natCast.mp ⟨_,e.symm⟩

theorem rootsProd {i : ℕ} (s : Multiset ℂ) (h : ∀ z ∈ s,z^i=2) :
    s.prod ^ i = 2^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.prod_cons,Multiset.card_cons,mul_pow,h z (by simp),
      ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)),pow_succ,mul_comm]

theorem rootDiv {i : ℕ} (hi : 0 < i) (P : ℚ[X]) (mon : P.Monic)
    (h : ∀ z : ℂ,(P.map (algebraMap ℚ ℂ)).eval z=0 → z^i=2) :
    i ∣ P.natDegree := by
  let Q := P.map (algebraMap ℚ ℂ)
  have qm : Q.Monic := mon.map _
  have sp := IsAlgClosed.splits Q
  have d : Q.natDegree=P.natDegree := natDegree_map _
  have e := rootsProd (i:=i) Q.roots (fun z hz => h z ((mem_roots qm.ne_zero).mp hz))
  rw [splits_iff_card_roots.mp sp,d] at e
  have c := coeff_zero_eq_prod_roots_of_monic_of_splits qm sp
  rw [d] at c
  have cc : algebraMap ℚ ℂ ((-1:ℚ)^P.natDegree*P.coeff 0)=Q.roots.prod := by
    rw [map_mul,map_pow,map_neg,map_one,←coeff_map,c,←mul_assoc,←mul_pow]
    simp
  apply ratPow (q:=(-1:ℚ)^P.natDegree*P.coeff 0) hi
  apply (algebraMap ℚ ℂ).injective
  rw [map_pow,cc,map_pow,map_ofNat,e]

end
end Orbit119
#print axioms Orbit119.ratPow
#print axioms Orbit119.rootDiv
