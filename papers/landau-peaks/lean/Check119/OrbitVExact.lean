import Check119.OrbitVInterp
namespace Orbit119
open Finset Polynomial
noncomputable section
variable {I R K : Type} [DecidableEq I] [Field K] [DecidableEq K]
variable (s : Finset R) (T : R → I → K)

def Present (A : Finset I) (x : I → K) := ∃ r ∈ s,Match A (T r) x

omit [DecidableEq I] [DecidableEq K] [Field K] in
theorem restrict_eq (A : Finset I) (x y : I → K) :
    (fun j : A => x j)=(fun j : A => y j) ↔ Match A x y := by
  constructor
  · exact fun e j h => congrFun e ⟨j,h⟩
  exact fun e => funext fun j => e _ j.property

theorem oneLayer (A : Finset I) (i : I) :
    ∃ q : Layer A K,q.Monic ∧ q.natDegree=width s T A i ∧
      ∀ x,Present s T A x → ((spec q x).eval (x i)=0 ↔ Present s T (insert i A) x) := by
  classical
  let U := fun r : R => fun j : A => T r j
  let ext := fun u : A → K => (s.filter (fun r => U r=u)).image (fun r => T r i)
  let n := width s T A i
  have per (u : A → K) : ∃ p : K[X],u ∈ s.image U →
      p.Monic ∧ p.natDegree=n ∧ ∀ z,p.eval z=0 ↔ z ∈ ext u := by
    by_cases h : u ∈ s.image U
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      have e : ext (U r)=values s T A r i := by
        unfold ext U values
        congr 1
        apply filter_congr
        exact fun y _ => restrict_eq A (T y) (T r)
      obtain ⟨p,hp⟩ := padRoots (ext (U r)) n
        ⟨T r i,mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,rfl⟩,rfl⟩⟩
        (by rw [e];exact le_sup (f:=fun r => (values s T A r i).card) hr)
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  let P := fun u => Classical.choose (per u)
  have E (u) (h : u ∈ s.image U) := Classical.choose_spec (per u) h
  obtain ⟨q,m,d,r⟩ := realizeFibers (s.image U) n P (fun u h => ⟨(E u h).1,(E u h).2.1⟩)
  refine ⟨q,m,d,?_⟩
  rintro x ⟨y,hy,h⟩
  have u : (fun j : A => x j) ∈ s.image U :=
    mem_image.mpr ⟨y,hy,(restrict_eq _ _ _).mpr h⟩
  rw [spec,r _ u,(E _ u).2.2]
  constructor
  · intro a
    obtain ⟨z,hz,f⟩ := mem_image.mp a
    obtain ⟨hs,g⟩ := mem_filter.mp hz
    exact ⟨z,hs,fun j hj => by
      rcases mem_insert.mp hj with rfl|h'
      · exact f
      exact (restrict_eq A (T z) x).mp g j h'⟩
  rintro ⟨z,hz,g⟩
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,(restrict_eq A (T z) x).mpr
    (fun j hj => g j (mem_insert_of_mem hj))⟩,g i (mem_insert_self ..)⟩

abbrev Chain (I K : Type) [Field K] := ∀ A : Finset I,I → Layer A K
def sat (c : Chain I K) (x : I → K) : Finset I → List I → Prop
 | _,[] => True
 | A,i::l => (spec (c A i) x).eval (x i)=0 ∧ sat c x (insert i A) l

theorem exactChain [Fintype I] (hs : s.Nonempty) :
    ∃ c : Chain I K, (∀ A i,(c A i).Monic ∧ (c A i).natDegree=width s T A i) ∧
      ∀ l,order l → ∀ x,sat c x ∅ l ↔ ∃ y ∈ s,T y=x := by
  let c : Chain I K := fun A i => Classical.choose (oneLayer s T A i)
  have E (A i) := Classical.choose_spec (oneLayer s T A i)
  refine ⟨c,fun A i => ⟨(E A i).1,(E A i).2.1⟩,?_⟩
  intro l h x
  have eq (A : Finset I) (t : List I) (u : Present s T A x) :
      sat c x A t ↔ Present s T (A ∪ t.toFinset) x := by
    induction t generalizing A with
    | nil => simp [sat,u]
    | cons i t ih =>
      rw [sat,show (spec (c A i) x).eval (x i)=0 ↔ _ from (E A i).2.2 x u,
        List.toFinset_cons,union_insert,←insert_union]
      constructor
      · exact fun ⟨a,b⟩ => (ih _ a).mp b
      intro e
      obtain ⟨z,hz,q⟩ := e
      have a : Present s T (insert i A) x := ⟨z,hz,fun j hj => q j (mem_union_left _ hj)⟩
      exact ⟨a,(ih _ a).mpr ⟨z,hz,q⟩⟩
  obtain ⟨y,hy⟩ := hs
  rw [eq _ _ ⟨y,hy,by simp [Match]⟩,h.2,empty_union]
  exact exists_congr fun z => and_congr_right fun _ =>
    ⟨fun e => funext fun i => e i (mem_univ _), fun e j _ => congrFun e j⟩
end
end Orbit119
#print axioms Orbit119.oneLayer
#print axioms Orbit119.exactChain
