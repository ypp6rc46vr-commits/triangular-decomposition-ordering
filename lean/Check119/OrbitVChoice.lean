import Check119.OrbitVGreedy
namespace Orbit119
noncomputable section
open Polynomial Finset

theorem Nstrict {m : ℕ} (hm : 4 ≤ m) : m < N m := by
  have a : m ∈ idx m := mem_Icc.mpr (by omega)
  have b : 2 ∈ (idx m).erase m := mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  have l : 2 ≤ ∑ i ∈ (idx m).erase m,i := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) b
  unfold N
  rw [←sum_erase_add _ _ a]
  omega

theorem L_ge {m : ℕ} (hm : 2 ≤ m) : m ≤ L m :=
  Nat.le_of_dvd (Lpos m) (dvd_lcm (s:=idx m) (b:=m) (f:=id) (mem_Icc.mpr ⟨hm,le_rfl⟩))

theorem bestRatSide {m : ℕ} (hm : 4 ≤ m) (b : Bool) :
    IsLeast {d | ∃ (F : ℚ[X]) (G : Polynomial ℚ[X]),
      F.Monic ∧ G.Monic ∧ 0 < F.natDegree ∧ 0 < G.natDegree ∧
      (∀ x y,pairSol F G x y ↔ read m b x y) ∧ max F.natDegree G.natDegree=d}
      (if b then N m else L m) := by
  obtain ⟨u,v,_⟩ := base_spec m b
  have ns := Nstrict hm
  have ls := L_ge (m:=m) (by omega)
  constructor
  · cases b
    · obtain ⟨G,g,d,e⟩ := lowFirst m
      change _ = m-1 at v
      change ∃ F G, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ = L m
      exact ⟨_,_,u,g,by omega,by omega,e,by omega⟩
    obtain ⟨G,g,d,e⟩ := highFirst m
    change _ = N m at v
    change ∃ F G, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ = N m
    exact ⟨_,_,u,g,by omega,by omega,e,by omega⟩
  rintro _ ⟨F,G,a,q,_,p,e,rfl⟩
  cases b
  · exact le_max_of_le_right (lowBound q p e)
  have lb := base_bound m true (F.map (algebraMap ℚ ℂ)) (a.map _).ne_zero
    (fun x y t => by rw [eval_map,←aeval_def];exact ((e x y).mpr t).1)
  rw [natDegree_map] at lb
  exact le_max_of_le_left lb

theorem highLift (m : ℕ) :
    ∃ G : Polynomial ℂ[X], G.Monic ∧ G.natDegree=1 ∧
    ∀ x y,complexSol ((base m true).map (algebraMap ℚ ℂ)) G x y ↔ oneSide m y x := by
  obtain ⟨G,g,d,e⟩ := highFirst m
  let f := mapRingHom (algebraMap ℚ ℂ)
  refine ⟨_,g.map f,(g.natDegree_map f).trans d,?_⟩
  intro x y
  have r : (aeval (R:=ℂ) x).toRingHom.comp f=(aeval (R:=ℚ) x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro z;simp [f]
    simp [f]
  rw [←e,pairSol,complexSol,eval_map,←aeval_def,Polynomial.map_map,r,ratSpec]

theorem lowLift (m : ℕ) :
    ∃ G : Polynomial ℂ[X], G.Monic ∧ G.natDegree=m ∧
    ∀ x y,complexSol ((base m false).map (algebraMap ℚ ℂ)) G x y ↔ oneSide m x y := by
  obtain ⟨G,g,d,e⟩ := complexAchieve m
  refine ⟨G,g,d,?_⟩
  intro x y
  rw [complexSol,eval_map,←aeval_def,(base_spec _ _).2.2]
  constructor
  · rintro ⟨⟨i,hi,h⟩,r⟩
    change x=i at h
    subst x
    have v := (e i y).mp ⟨by
      rw [eval_map,←aeval_def,(first_spec _).2.2.2]
      exact ⟨(i,false),cell_mem.mpr hi,rfl⟩,r⟩
    exact ⟨i,hi,rfl,(target_at hi y).mp v⟩
  rintro ⟨i,hi,v,h⟩
  exact ⟨⟨i,hi,v⟩,((e x y).mpr (Or.inl ⟨i,hi,v,h⟩)).2⟩

theorem lowComplexBound {m : ℕ} (hm : 2 ≤ m) {F : ℂ[X]} {G : Polynomial ℂ[X]}
    (mon : G.Monic) (e : ∀ x y,complexSol F G x y ↔ oneSide m x y) :
    m ≤ G.natDegree := by
  let P : ℂ[X] := X^m-C 2
  let H := G.map (aeval (m:ℂ)).toRingHom
  have pm : P.Monic := monic_X_pow_sub_C _ (by omega)
  have sep : P.Separable := separable_X_pow_sub_C _ (by exact_mod_cast (show m ≠ 0 by omega)) (by norm_num)
  have he : H.Monic := mon.map _
  have sub : P.roots.toFinset ⊆ H.roots.toFinset := by
    intro x hx
    have u := (mem_roots pm.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    simp [IsRoot,P,sub_eq_zero] at u
    exact Multiset.mem_toFinset.mpr ((mem_roots he.ne_zero).mpr
      (((e m x).mpr ⟨m,mem_Icc.mpr ⟨hm,le_rfl⟩,rfl,u⟩).2))
  have lb := (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [Multiset.toFinset_card_of_nodup (nodup_roots sep),splits_iff_card_roots.mp (IsAlgClosed.splits _),
      show P.natDegree=m from natDegree_X_pow_sub_C,show H.natDegree=G.natDegree from mon.natDegree_map _] at lb
  exact lb

theorem bestComplexSide {m : ℕ} (hm : 4 ≤ m) (b : Bool) :
    IsLeast {d | ∃ (F : ℂ[X]) (G : Polynomial ℂ[X]),
      F.Monic ∧ G.Monic ∧ 0 < F.natDegree ∧ 0 < G.natDegree ∧
      (∀ x y,complexSol F G x y ↔ read m b x y) ∧ max F.natDegree G.natDegree=d}
      (if b then N m else m) := by
  obtain ⟨u,v,_⟩ := base_spec m b
  have ns := Nstrict hm
  constructor
  · cases b
    · obtain ⟨G,g,d,e⟩ := lowLift m
      change _ = m-1 at v
      exact ⟨_,G,u.map (algebraMap ℚ ℂ),g,by rw [natDegree_map];omega,by omega,e,
        by rw [natDegree_map];simp;omega⟩
    obtain ⟨G,g,d,e⟩ := highLift m
    change _ = N m at v
    exact ⟨_,G,u.map (algebraMap ℚ ℂ),g,by rw [natDegree_map];omega,by omega,e,
      by rw [natDegree_map];simp;omega⟩
  rintro _ ⟨F,G,a,q,_,_,e,rfl⟩
  cases b
  · exact le_max_of_le_right (lowComplexBound (m:=m) (by omega) q e)
  exact le_max_of_le_left (base_bound m true F a.ne_zero (fun x y t => ((e x y).mpr t).1))
end
end Orbit119
#print axioms Orbit119.bestRatSide
#print axioms Orbit119.bestComplexSide
