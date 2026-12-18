import Mathlib.Data.Rat.Lemmas
import Check119.SignPairDense
import Mathlib.Tactic.Ring
namespace Cube121

def tern (x : ℤ) := -1≤x ∧ x≤1

theorem kernel {x y t h : ℤ} (a : tern x) (b : tern y) (c : tern t)
    (sum : x+y=h) (diff : t=x-y) :
    (h=0 → x=0 ∧ y=0 ∧ t=0) ∧ (h=1 → x=0 ∨ x=1) := by
  unfold tern at *
  omega

theorem onehot {x y z p : ℤ} (x' : x=0 ∨ x=1) (y' : y=0 ∨ y=1) (z' : z=0 ∨ z=1)
    (a : p=x+y) (b : 1=p+z) :
    (x=1 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=0) ∨ (x=0 ∧ y=0 ∧ z=1) := by omega

theorem edge {x y : ℤ} (a : x=0 ∨ x=1) (b : y=0 ∨ y=1) :
    tern (x+y) ↔ ¬ (x=1 ∧ y=1) := by unfold tern;omega

theorem realize (x : ℤ) (h : tern x) :
    ∃ a b : ℤ,(a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧ a-b=2*x := by
  unfold tern at h
  rcases (show x= -1 ∨ x=0 ∨ x=1 by omega) with rfl|rfl|rfl
  · exact ⟨-1,1,by norm_num⟩
  · exact ⟨1,1,by norm_num⟩
  exact ⟨1,-1,by norm_num⟩

-- With h=2*bit-1, the common T is 4*binary code plus a fixed translation.
def code (x : ℕ → Bool) := SignPair.read (fun i => (2:ℤ)^i) x
theorem common (x y : ℕ → Bool) (n : ℕ) {a b : ℤ}
    (left : a=1 ∨ a= -1) (right : b=1 ∨ b= -1)
    (eq : a+4*code x n=b+4*code y n) : ∀ i<n,x i=y i := by
  have h : code x n=code y n := by omega
  apply (SignPair.separate _ (fun i => 2^i) _ (by decide) _ x y n).2 h
  · intro i
    left
    simp
  intro i
  simp [pow_succ,mul_comm]

theorem inverse {T D sum : ℚ} (h : 0<D) (e : sum=T+(D-1)*T) :
    sum/D=T := (div_eq_iff (ne_of_gt h)).mpr (by rw [e];ring)

-- The merge admits both representative values on the same zero slice.
theorem merge (t a : ℤ) (s : t=1 ∨ t= -1) (u : a=1 ∨ a= -1) :
    ∃ b : ℤ,(b=1 ∨ b= -1) ∧ a+t*b=0 := by
  exact ⟨-t*a,by rcases s with rfl|rfl <;> rcases u with rfl|rfl <;> norm_num⟩

theorem reverse {n : ℕ} {a v t : ℤ} (size : -(2*(n:ℤ)+1)≤a ∧ a≤2*(n:ℤ)+1)
    (odd : a%2=1) (s : t=1 ∨ t= -1) (val : v= -2 ∨ v=0 ∨ v=2) :
    -(2*((n:ℤ)+1)+1)≤t*(v-a) ∧ t*(v-a)≤2*((n:ℤ)+1)+1 ∧ (t*(v-a))%2=1 := by
  rcases s with rfl|rfl <;> simp <;> omega
end Cube121
