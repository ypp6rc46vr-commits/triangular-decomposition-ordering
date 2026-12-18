import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
namespace SignPair

theorem decode {b c B C : ℚ} (hb : b=1 ∨ b=2) (hc : c=3 ∨ c=5)
    (hB : B=1 ∨ B=2) (hC : C=3 ∨ C=5)
    {x y : ℚ} (hx : 0≤x ∧ x<1/4) (hy : 0≤y ∧ y<1/4)
    {e : ℚ} (he : e=1 ∨ e= -1) :
    (b+c+(1+e)*x=B+C+(1+e)*y ↔ b=B ∧ c=C ∧ (e= -1 ∨ x=y)) ∧
    (b+x=B+y ↔ b=B ∧ x=y) ∧ (c+e*x=C+e*y ↔ c=C ∧ x=y) ∧
    0<b+c+(1+e)*x ∧ b+c+(1+e)*x<8 ∧ 0<c+e*x := by
  rcases he with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hB with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hC with rfl|rfl <;>
    norm_num <;> (repeat' first | constructor | intro) <;> linarith

-- On an induced path a strict local time maximum violates earlier-neighbor adjacency.
theorem convex (t : ℕ → ℕ) (n : ℕ)
    (adj : ∀ i,i<n → t i≠t (i+1))
    (peo : ∀ i,i+1<n → t i<t (i+1) → t (i+2)<t (i+1) → False)
    (j : ℕ) (hj : j≤n) : t j≤max (t 0) (t n) := by
  induction n generalizing j with
  | zero => simp [show j=0 by omega]
  | succ n ih =>
    by_cases e : j=n+1
    · rw [e];exact le_max_right _ _
    have prev := ih (fun i h => adj i (by omega)) (fun i h => peo i (by omega)) j (by omega)
    by_cases h : t n≤t (n+1)
    · exact prev.trans (max_le_max le_rfl h)
    have down : ∀ i,i≤n → t (i+1)<t i := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => omega
      | of_succ i hi ih =>
        exact lt_of_le_of_ne (le_of_not_gt (fun g => peo i (by omega) g ih)) (adj i (by omega)).symm
    have a : ∀ k,k≤n → t k≤t 0 := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ i ih => exact (down i (by omega)).le.trans (ih (by omega))
    exact (a j (by omega)).trans (le_max_left _ _)

def D (m b : ℕ) := min (2*b+1) (2*m)
def H (m b : ℕ) := min (2*b+2) (2*m)
def cut (m a b : ℕ) := min (D m a) (D m b-H m a)

theorem lower {m a b r j known h : ℕ}
    (first : D m r≤h) (separator : r<a → b≤j ∧ known≤H m a)
    (jump : D m j-known≤h) : cut m a b≤h := by
  unfold cut D H at *
  by_cases e : r<a
  · specialize separator e
    omega
  omega

theorem attain {m h r a b : ℕ}
    (largest : ∀ i,r<i → i≤m → h<D m i) (hr : r<a) (ha : a≤m)
    (edge : cut m a b≤h) : D m b-H m a≤h := by
  unfold cut at edge
  have e := largest a hr ha
  omega

theorem fan {m : ℕ} (hm : 4≤m) :
    (∀ a,1≤a → a<m → cut m a m≤m-1) ∧
    (∃ a,1≤a ∧ a<m ∧ cut m a m=m-1) ∧ (∀ b,cut m 1 b≤3) := by
  unfold cut D H
  refine ⟨by intros;omega,⟨(m-1)/2,by omega⟩,by intros;omega⟩

theorem fill {m E : ℕ} (hm : 4≤m)
    (cross : (m-3)*2^m ≤ E*2^(m-2)) : 4*(m-3)≤E := by
  have e : (2:ℕ)^m=4*2^(m-2) := by
    conv_lhs => rw [show m=2+(m-2) by omega,pow_add]
    rfl
  rw [e,← mul_assoc,mul_comm (m-3)] at cross
  exact Nat.le_of_mul_le_mul_right cross (by positivity)
end SignPair
