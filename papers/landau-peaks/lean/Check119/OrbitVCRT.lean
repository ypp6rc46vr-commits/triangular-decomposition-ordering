import Check119.OrbitVCells
import Check119.OrbitVExact
namespace Orbit119
noncomputable section
open Polynomial Finset
variable {I K : Type} [Field K] [Algebra K ℂ]

theorem crtScalar (s : Finset I) (f : I → K[X])
    (cop : ∀ i ∈ s,∀ j ∈ s,i≠j → IsCoprime (f i) (f j)) (c : I → K) :
    ∃ p : K[X],∀ i ∈ s,∀ x : ℂ,aeval x (f i)=0 → aeval x p=algebraMap K ℂ (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,e⟩ := ih (fun j hj k hk => cop j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have h : IsCoprime (f i) (∏ j ∈ s,f j) :=
      IsCoprime.prod_right fun j hj => cop i (mem_insert_self ..) j
        (mem_insert_of_mem hj) (by rintro rfl;contradiction)
    obtain ⟨u,v,b⟩ := h
    refine ⟨p+(C (c i)-p)*(v*∏ j ∈ s,f j),?_⟩
    intro j hj x hx
    rcases mem_insert.mp hj with rfl|m
    · have t := congrArg (aeval x) b
      simp only [map_add,map_mul,hx,mul_zero,zero_add,map_one] at t
      rw [map_add,map_mul,map_mul,t,mul_one,map_sub,aeval_C];ring
    have t : aeval x (∏ j ∈ s,f j)=0 := by
      rw [_root_.map_prod];exact prod_eq_zero m hx
    rw [map_add,map_mul,map_mul,t,mul_zero,mul_zero,add_zero,e _ m x hx]

theorem crtMonic (s : Finset I) (f : I → K[X])
    (cop : ∀ i ∈ s,∀ j ∈ s,i≠j → IsCoprime (f i) (f j))
    (D : ℕ) (P : I → K[X]) (hp : ∀ i ∈ s,(P i).Monic ∧ (P i).natDegree=D) :
    ∃ G : Polynomial K[X], G.Monic ∧ G.natDegree=D ∧
      ∀ i ∈ s,∀ x : ℂ,aeval x (f i)=0 →
        G.map (aeval x).toRingHom=(P i).map (algebraMap K ℂ) := by
  have e (j : ℕ) := crtScalar s f cop (fun i => (P i).coeff j)
  let c := fun j => Classical.choose (e j)
  obtain ⟨m,d⟩ := lift_spec D c
  refine ⟨_,m,d,?_⟩
  intro i hi x hx
  apply lift_map _ _ _ _ ((hp _ hi).1.map _) (by rw [natDegree_map,(hp _ hi).2])
  intro j
  rw [coeff_map]
  exact Classical.choose_spec (e j) i hi x hx

def front (m : ℕ) := (((first m).map (algebraMap ℚ ℂ)).roots).toFinset

theorem front_size (m : ℕ) : (front m).card=size m := by
  obtain ⟨_,d,q,_⟩ := first_spec m
  rw [front,Multiset.toFinset_card_of_nodup (nodup_roots q.map),
    splits_iff_card_roots.mp (IsAlgClosed.splits _),natDegree_map,d]

theorem front_mem (m : ℕ) (x : ℂ) : x ∈ front m ↔ ∃ a ∈ cells m,belongs a x := by
  obtain ⟨u,_,_,v⟩ := first_spec m
  rw [front,Multiset.mem_toFinset,mem_roots (u.map _).ne_zero,IsRoot,eval_map,←aeval_def,v]

theorem front_image (m : ℕ) (x : ℂ) : x ∈ front m ↔ ∃ y,target m x y := by
  rw [front_mem]
  constructor
  · rintro ⟨⟨i,b⟩,hi,e⟩
    have d := (mem_Icc.mp (cell_mem.mp hi)).1
    cases b
    · obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (2:ℂ) (n:=i) (by simp at d;omega)
      exact ⟨y,Or.inl ⟨i,cell_mem.mp hi,e,hy⟩⟩
    exact ⟨i,Or.inr ⟨i,cell_mem.mp hi,rfl,e⟩⟩
  rintro ⟨y,t⟩
  obtain ⟨a,ha,e,_⟩ := (target_iff m x y).mp t
  exact ⟨a,ha,e⟩

theorem firstBound {m : ℕ} (F : ℂ[X]) (ne : F ≠ 0)
    (h : ∀ x y,target m x y → F.eval x=0) : size m ≤ F.natDegree := by
  have sub : front m ⊆ F.roots.toFinset := by
    intro x hx
    obtain ⟨y,t⟩ := (front_image _ _).mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (h _ _ t))
  rw [←front_size]
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
end
end Orbit119
#print axioms Orbit119.crtMonic
#print axioms Orbit119.front_size
#print axioms Orbit119.firstBound
