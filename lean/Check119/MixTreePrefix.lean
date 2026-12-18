import Check119.CySparse
import Mathlib.Data.Finset.Card
namespace Mix119
open Finset Equiv
noncomputable section
variable {V : Type} [DecidableEq V] {n : ℕ} [NeZero n]
abbrev Row (n : ℕ) (V : Type) := Fin n → V
abbrev Order (n : ℕ) := Perm (Fin n)

def atRank (σ : Order n) (x : Row n V) (k : ℕ) := x (σ (if h : k < n then ⟨k,h⟩ else 0))

def pref (σ : Order n) (x : Row n V) : ℕ → List V
  | 0 => []
  | k+1 => atRank σ x k :: pref σ x k

def nodes (σ : Order n) (X : Finset (Row n V)) (k : ℕ) := X.image (fun x => pref σ x k)
def nextVals (σ : Order n) (X : Finset (Row n V)) (k : ℕ) (p : List V) :=
  (X.filter fun x => pref σ x k = p).image (fun x => atRank σ x k)

omit [DecidableEq V] in
theorem finalInj (σ : Order n) : Function.Injective (fun x : Row n V => pref σ x n) := by
  intro x y h
  have eq (k) (e : pref σ x k = pref σ y k) (i) (hi : i < k) : atRank σ x i = atRank σ y i := by
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [pref,List.cons.injEq] at e
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|a
      · exact ih e.2 a
      rw [a,e.1]
  funext j
  simpa [atRank] using eq n h (σ.symm j).val (σ.symm j).isLt

theorem countStep (σ : Order n) (X : Finset (Row n V)) (k : ℕ) :
    (nodes σ X (k+1)).card = ∑ p ∈ nodes σ X k, (nextVals σ X k p).card := by
  let U := fun p => (nextVals σ X k p).image (fun a => a::p)
  have e : nodes σ X (k+1) = (nodes σ X k).biUnion U := by
    ext w
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,mem_image.mpr
        ⟨_,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩,rfl⟩⟩
    intro h
    obtain ⟨p,_,a⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp a
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,by simp [pref,(mem_filter.mp hx).2]⟩
  rw [e,card_biUnion]
  · exact sum_congr rfl fun p _ => card_image_of_injective _ (fun a b h => (List.cons.inj h).1)
  intro i _ j _ neq
  apply disjoint_left.mpr
  intro w hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,e⟩ := mem_image.mp hj
  exact neq (List.cons.inj e).2.symm

theorem first (σ : Order n) {X : Finset (Row n V)} (hx : X.Nonempty) :
    (nodes σ X 0).card = 1 := by simp [nodes,pref,Finset.image_const hx]
theorem last (σ : Order n) (X : Finset (Row n V)) :
    (nodes σ X n).card = X.card := card_image_of_injective _ (finalInj σ)
end
end Mix119
#print axioms Mix119.finalInj
#print axioms Mix119.countStep
#print axioms Mix119.first
#print axioms Mix119.last
