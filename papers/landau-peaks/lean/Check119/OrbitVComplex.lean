import Check119.OrbitVRat
namespace Orbit119
noncomputable section
open Polynomial Finset

theorem complexCell {m : ℕ} {a : J} (h : a ∈ cells m) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree=m ∧ ∀ y,p.eval y=0 ↔ extendsAt a y := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (cell_mem.mp h)
  have pos : 0 < m := by omega
  have n : 0 < a.1 := by omega
  unfold extendsAt
  split
  · refine ⟨_,(monic_X_sub_C (a.1:ℂ)).pow m,by rw [natDegree_pow,natDegree_X_sub_C,mul_one],?_⟩
    intro y
    rw [eval_pow,pow_eq_zero_iff pos.ne']
    simp [sub_eq_zero]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (2:ℂ) n
  have r := monic_X_pow_sub_C (2:ℂ) n.ne'
  have s := (monic_X_sub_C z).pow (m-a.1)
  refine ⟨_,r.mul s,?_,?_⟩
  · rw [natDegree_mul r.ne_zero s.ne_zero,natDegree_X_pow_sub_C,natDegree_pow,
      natDegree_X_sub_C,mul_one];omega
  intro y
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_C,mul_eq_zero,sub_eq_zero]
  refine or_iff_left_of_imp (fun h => ?_)
  have t : y=z := by by_contra ne;exact pow_ne_zero _ (sub_ne_zero.mpr ne) h
  rwa [t]

theorem complexRow (m : ℕ) (x : ℂ) :
    ∃ p : ℂ[X], x ∈ front m →
      p.Monic ∧ p.natDegree=m ∧ ∀ y,p.eval y=0 ↔ target m x y := by
  by_cases h : x ∈ front m
  · obtain ⟨a,ha,t⟩ := (front_mem m x).mp h
    obtain ⟨p,u,v,e⟩ := complexCell ha
    refine ⟨p,fun _ => ⟨u,v,?_⟩⟩
    intro y
    rw [e,target_iff]
    refine ⟨fun z => ⟨a,ha,t,z⟩,?_⟩
    rintro ⟨b,hb,w,z⟩
    rwa [uniqueCell ha hb t w]
  exact ⟨0,fun e => False.elim (h e)⟩

def complexSol (F : ℂ[X]) (G : Polynomial ℂ[X]) (x y : ℂ) : Prop :=
  F.eval x=0 ∧ (G.map (aeval x).toRingHom).eval y=0

theorem complexAchieve (m : ℕ) :
    ∃ G : Polynomial ℂ[X],G.Monic ∧ G.natDegree=m ∧
      ∀ x y,complexSol ((first m).map (algebraMap ℚ ℂ)) G x y ↔ target m x y := by
  let P := fun x => Classical.choose (complexRow m x)
  have e (x : ℂ) (h : x ∈ front m) := Classical.choose_spec (complexRow m x) h
  have cop (x : ℂ) (_ : x ∈ front m) (z : ℂ) (_ : z ∈ front m) (ne : x≠z) :
      IsCoprime (X-C x) (X-C z) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro y
    simp [sub_eq_zero]
    exact or_iff_not_imp_left.mpr (fun t => by simpa [not_not.mp t] using ne)
  obtain ⟨G,u,v,r⟩ := crtMonic (front m) (fun x => X-C x) cop m P
    (fun x hx => ⟨(e x hx).1,(e x hx).2.1⟩)
  refine ⟨G,u,v,?_⟩
  intro x y
  have t (h : x ∈ front m) : (G.map (aeval x).toRingHom).eval y=0 ↔ target m x y := by
    rw [r x h x (by simp)]
    change ((P x).map (RingHom.id ℂ)).eval y=0 ↔ _
    rw [Polynomial.map_id]
    exact (e _ h).2.2 _
  rw [complexSol,eval_map,←aeval_def,(first_spec m).2.2.2 x,←front_mem]
  exact ⟨fun h => (t h.1).mp h.2,fun a => by
    have q := (front_image m x).mpr ⟨y,a⟩
    exact ⟨q,(t q).mpr a⟩⟩

theorem bestComplex {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    IsLeast {d | ∃ (F : ℂ[X]) (G : Polynomial ℂ[X]),
      F.Monic ∧ G.Monic ∧ 0 < F.natDegree ∧ 0 < G.natDegree ∧
      (∀ x y,complexSol F G x y ↔ ordered b m x y) ∧ max F.natDegree G.natDegree=d}
      (size m) := by
  obtain ⟨G,g,d,h⟩ := complexAchieve m
  obtain ⟨u,v,_⟩ := first_spec m
  have s := size_ge hm
  refine ⟨⟨_,G,u.map (algebraMap ℚ ℂ),g,by rw [natDegree_map];omega,by omega,
    fun x y => (h x y).trans (order_equiv _ _ _ _).symm,by rw [natDegree_map];omega⟩,?_⟩
  rintro _ ⟨F,Q,a,_,_,_,e,rfl⟩
  exact le_max_of_le_left (firstBound F a.ne_zero
    (fun x y t => ((e x y).mpr ((order_equiv _ _ _ _).mpr t)).1))
end
end Orbit119
#print axioms Orbit119.complexAchieve
#print axioms Orbit119.bestComplex
