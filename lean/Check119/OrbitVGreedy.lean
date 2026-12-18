import Check119.OrbitVInput
namespace Orbit119
noncomputable section
open Polynomial Finset

def N (m : ℕ) := ∑ i ∈ idx m,i
def base (m : ℕ) (b : Bool) := ∏ i ∈ idx m,factor (i,b)
def read (m : ℕ) (b : Bool) (x y : ℂ) := if b then oneSide m y x else oneSide m x y

theorem idx_card (m : ℕ) : (idx m).card=m-1 := by rw [idx,Nat.card_Icc];omega
theorem N_size (m : ℕ) : size m=N m+(m-1) := by simp [size,N,sum_add_distrib,idx_card]

theorem base_spec (m : ℕ) (b : Bool) :
    (base m b).Monic ∧ (base m b).natDegree=(if b then N m else m-1) ∧
      ∀ x : ℂ,aeval x (base m b)=0 ↔ ∃ i ∈ idx m,belongs (i,b) x := by
  have u (i) (h : i ∈ idx m) : (factor (i,b)).Monic := by
    have a := (mem_Icc.mp h).1
    cases b
    · exact monic_X_sub_C _
    exact monic_X_pow_sub_C _ (show i ≠ 0 by omega)
  refine ⟨monic_prod_of_monic _ _ u,?_,?_⟩
  · rw [base,natDegree_prod_of_monic _ _ u]
    cases b
    · change (∑ i ∈ idx m,((X:ℚ[X])-C (i:ℚ)).natDegree)=m-1
      simp only [natDegree_X_sub_C,sum_const,nsmul_eq_mul,mul_one,idx_card,Nat.cast_id]
    change (∑ i ∈ idx m,((X:ℚ[X])^i-C 2).natDegree)=N m
    simp only [natDegree_X_pow_sub_C,N]
  intro x
  simp [base,map_prod,prod_eq_zero_iff,factor_eval]

theorem base_image (m : ℕ) (b : Bool) (x : ℂ) :
    aeval x (base m b)=0 ↔ ∃ y,read m b x y := by
  rw [(base_spec m b).2.2]
  cases b
  · constructor
    · rintro ⟨i,h,e⟩
      have l := (mem_Icc.mp h).1
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (2:ℂ) (n:=i) (by omega)
      exact ⟨y,i,h,e,hy⟩
    rintro ⟨y,i,h,e,_⟩
    exact ⟨i,h,e⟩
  constructor
  · rintro ⟨i,h,e⟩
    exact ⟨i,i,h,rfl,e⟩
  rintro ⟨y,i,h,_,e⟩
  exact ⟨i,h,e⟩

theorem base_bound (m : ℕ) (b : Bool) (F : ℂ[X]) (ne : F ≠ 0)
    (h : ∀ x y,read m b x y → F.eval x=0) :
    (if b then N m else m-1) ≤ F.natDegree := by
  obtain ⟨u,v,t⟩ := base_spec m (!b)
  have q := firstBound (m:=m) (F*((base m (!b)).map (algebraMap ℚ ℂ)))
    (mul_ne_zero ne (u.map _).ne_zero) (by
      intro x y e
      rw [eval_mul,mul_eq_zero,eval_map,←aeval_def,base_image]
      cases b
      · exact e.imp (h x y) (fun a => ⟨y,a⟩)
      exact e.symm.imp (h x y) (fun a => ⟨y,a⟩))
  rw [natDegree_mul ne (u.map _).ne_zero,natDegree_map,v,N_size] at q
  cases b <;> simp at q ⊢ <;> omega

theorem highFirst (m : ℕ) : ∃ G : Polynomial ℚ[X],G.Monic ∧ G.natDegree=1 ∧
    ∀ x y,pairSol (base m true) G x y ↔ oneSide m y x := by
  have cop (i) (hi : i ∈ idx m) (j) (hj : j ∈ idx m) (ne : i≠j) :
      IsCoprime (factor (i,true)) (factor (j,true)) :=
    coFactors _ (cell_mem.mpr hi) _ (cell_mem.mpr hj) (by simp [ne])
  obtain ⟨G,g,d,r⟩ := crtMonic (idx m) (fun i => factor (i,true)) cop 1 (fun i => X-C (i:ℚ))
    (fun i _ => ⟨monic_X_sub_C _,natDegree_X_sub_C _⟩)
  refine ⟨G,g,d,?_⟩
  intro x y
  have e (i) (hi : i ∈ idx m) (h : x^i=2) : (ratSpec G x).eval y=0 ↔ y=i := by
    rw [ratSpec,r i hi x ((factor_eval (i,true) x).mpr h),eval_map,←aeval_def]
    simp [sub_eq_zero]
  rw [pairSol,(base_spec _ _).2.2]
  constructor
  · rintro ⟨⟨i,hi,h⟩,z⟩
    exact ⟨i,hi,(e i hi h).mp z,h⟩
  rintro ⟨i,hi,v,h⟩
  exact ⟨⟨i,hi,h⟩,(e i hi h).mpr v⟩

theorem lowFirst (m : ℕ) : ∃ G : Polynomial ℚ[X],G.Monic ∧ G.natDegree=L m ∧
    ∀ x y,pairSol (base m false) G x y ↔ oneSide m x y := by
  obtain ⟨G,g,d,e⟩ := ratAchieve m
  refine ⟨G,g,d,?_⟩
  intro x y
  rw [pairSol,(base_spec _ _).2.2]
  constructor
  · rintro ⟨⟨i,hi,h⟩,r⟩
    change x=i at h
    subst x
    have t := (first_spec m).2.2.2 i
    have v := (e i y).mp ⟨t.mpr ⟨(i,false),cell_mem.mpr hi,rfl⟩,r⟩
    exact ⟨i,hi,rfl,(target_at hi y).mp v⟩
  rintro ⟨i,hi,v,h⟩
  exact ⟨⟨i,hi,v⟩,((e x y).mpr (Or.inl ⟨i,hi,v,h⟩)).2⟩

theorem lowBound {m : ℕ} {F : ℚ[X]} {G : Polynomial ℚ[X]}
    (mon : G.Monic) (pos : 0 < G.natDegree)
    (e : ∀ x y,pairSol F G x y ↔ oneSide m x y) : L m ≤ G.natDegree := by
  apply Nat.le_of_dvd pos
  apply Finset.lcm_dvd
  intro i hi
  have a := (mem_Icc.mp hi).1
  have v : 0 < i := by omega
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (2:ℂ) v
  have first := ((e i w).mpr ⟨i,hi,rfl,hw⟩).1
  rw [←mon.natDegree_map (evalRingHom (i:ℚ))]
  apply rootDiv v _ (mon.map _)
  intro z hz
  rw [ratSpec_at] at hz
  exact (target_at hi z).mp (Or.inl ((e i z).mp ⟨first,hz⟩))
end
end Orbit119
#print axioms Orbit119.base_bound
#print axioms Orbit119.highFirst
#print axioms Orbit119.lowFirst
#print axioms Orbit119.lowBound
