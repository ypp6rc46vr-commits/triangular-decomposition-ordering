import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
namespace ArityCheck121
open Finset
open scoped Classical

def sign (s : ℚ) := s=1 ∨ s= -1

-- One fixed base sign for the entire tuple of differences.
theorem edge {I : Type} (a b x y s : ℚ) (X Y : I → ℚ) (hs : sign s)
    (base : y-a*x=b*s) :
    (∀ i,Y i-a*X i=0 ∨ Y i-a*X i= -2*b*s) ↔
    (∀ i,∃ t,sign t ∧ (y+Y i)-a*(x+X i)=b*t) := by
  constructor
  · intro h i
    rcases h i with e|e
    · exact ⟨s,hs,by linarith⟩
    exact ⟨-s,by rcases hs with h|h <;> simp [sign,h],by linarith⟩
  intro h i
  obtain ⟨t,ht,e⟩ := h i
  have u : t=s ∨ t= -s := by
    rcases hs with h|h <;> rcases ht with k|k <;> simp [h,k]
  rcases u with k|k
  · left;rw [k] at e;linarith
  right;rw [k] at e;linarith

theorem nodes (a b x y v w s : ℚ)
    (e : y+w-a*(x+v)=b*s) :
    y-a*x=b*s-w+a*v := by linarith

theorem offsets (v w x y : ℚ) (h : x=y) : (x+v)-(y+w)=v-w := by linarith

-- Inject any partial sum set into the total range by fixing its complement.
theorem embed (S T : Finset ℚ) (a b : ℚ) (ne : a≠0)
    (sub : ∀ x∈S,a*x+b∈T) : S.card≤T.card := by
  apply card_le_card_of_injOn (fun x => a*x+b) sub
  intro x _ y _ h
  exact mul_left_cancel₀ ne (add_right_cancel h)

theorem pad {α : Type} (v : ℕ → α) (k m : ℕ) (h : 0<m) (e : m≤k) (y : α) :
    (∃ j<k,(if j<m then v j else v 0)=y) ↔ ∃ j<m,v j=y := by
  constructor
  · rintro ⟨j,hj,u⟩
    split at u
    next a => exact ⟨j,a,u⟩
    exact ⟨0,h,u⟩
  rintro ⟨j,hj,u⟩
  exact ⟨j,by omega,by rwa [if_pos hj]⟩
end ArityCheck121
