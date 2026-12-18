import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
namespace SignPair

def c : ℕ → ℕ
  | 0 | 1 | 2 => 1
  | j+3 => c (j+2)+c j

def alt : ℕ → ℕ
  | 0 => 1
  | j+1 => c (j+1)-alt j

theorem mono (i : ℕ) : c i≤c (i+1) := by
  match i with
  | 0 | 1 => decide
  | i+2 => rw [show c (i+3)=c (i+2)+c i by rfl]; omega

theorem pair (j : ℕ) : alt j≤c j ∧ 0<c j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have := mono j
    rw [alt]
    omega

theorem alternating (j : ℕ) : alt (j+1)+alt j=c (j+1) := by
  have h := (pair j).1.trans (mono j)
  rw [alt];omega

theorem triple (i : ℕ) : 2*c i≤c (i+3) ∧ c i≤alt (i+3) := by
  have a := (mono i).trans (mono (i+1))
  change c i≤c (i+2) at a
  have b := (pair (i+2)).1
  rw [alt,show c (i+3)=c (i+2)+c i by rfl]
  omega

theorem stride (i : ℕ) : 8*c i≤c (i+9) ∧ 4*alt i≤alt (i+9) := by
  have a := triple i
  have b := triple (i+3)
  have d := triple (i+6)
  simp only [Nat.add_assoc] at b d
  norm_num at b d
  have e := (pair i).1
  omega

def read (w : ℕ → ℤ) (x : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | n+1 => read w x n + if x n then w n else 0

theorem separate (w : ℕ → ℤ) (a : ℕ → ℕ)
    (mag : ∀ i,w i=(a i:ℤ) ∨ w i= -(a i:ℤ))
    (first : 0<a 0) (fast : ∀ i,2*a i≤a (i+1))
    (x y : ℕ → Bool) (n : ℕ) :
    (-(a n:ℤ)<read w x n-read w y n ∧ read w x n-read w y n<a n) ∧
    (read w x n=read w y n → ∀ i<n,x i=y i) := by
  induction n with
  | zero => simp [read,first]
  | succ n ih =>
    have h := fast n
    have m := mag n
    simp only [read]
    constructor
    · cases x n <;> cases y n <;> simp <;> omega
    intro e i hi
    have f : x n=y n := by
      cases u : x n <;> cases v : y n <;> simp [u,v] at * <;> omega
    rw [f] at e
    by_cases g : i=n
    · rwa [g]
    exact ih.2 (add_right_cancel e) i (by omega)

theorem countLag {g : ℕ} (h : 1≤g) (j : ℕ) (hj : j<(g-1)/9) :
    9*j<g ∧ 3+9*j<g-1 := by omega

theorem blockSkip {r i b L : ℕ} (a : r≤b*L) (next : (b+1)*L<i)
    (jump : i-r≤L) : False := by rw [Nat.add_mul,one_mul] at next;omega

theorem removed {X : Type} (U A : X → Prop) (x y : X)
    (ux : U x) (uy : U y) (ne : x≠y) (only : ∀ z,U z → (A z ↔ z=x))
    (gone : (∀ z,U z → ¬ A z) ∨ (∀ z,U z → A z)) : False := by
  rcases gone with g|g
  · exact g x ux ((only x ux).mpr rfl)
  exact ne ((only y uy).mp (g y uy)).symm
end SignPair
