import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Growing126

theorem wide (S D q r k z : ℤ) (ps : 0<S) (hr : 0≤r) (rs : r<S) :
    (0≤(q*S+r)-D*S*k-S*z ∧ (q*S+r)-D*S*k-S*z≤D*S+S-1) ↔
    q-D*k-D≤z ∧ z≤q-D*k := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left (show z+1 ≤ q-D*k-D by omega) ps.le]
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left (show q-D*k+1 ≤ z by omega) ps.le]
  · rintro ⟨a,b⟩
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a ps.le, mul_le_mul_of_nonneg_left b ps.le]

theorem narrow (S A q l r v z : ℤ) (pa : 0<A) (hr : 0≤r) (ra : r<A)
    (mul : A ∣ S) :
    let d := q*S+l*A+r
    (0≤d-A*v-S*(z+1) ∧ d-A*v-S*z≤A+S-1) ↔ A*(v-l) = S*(q-z-1) := by
  obtain ⟨t,rfl⟩ := mul
  dsimp only
  constructor
  · rintro ⟨a,b⟩
    rcases lt_trichotomy (v-l) (t*(q-z-1)) with h|h|h
    · nlinarith [mul_le_mul_of_nonneg_left (show v-l+1≤t*(q-z-1) by omega) pa.le]
    · rw [h]; ring
    · nlinarith [mul_le_mul_of_nonneg_left (show t*(q-z-1)+1≤v-l by omega) pa.le]
  · intro e
    constructor <;> nlinarith

theorem full (q D P H : ℤ) (p : 0<P) (d : 0<D) :
    (∀ k : ℤ, 0≤k → k<P → 0≤q-D*k-D ∧ q-D*k<H) ↔ D*P≤q ∧ q<H := by
  constructor
  · intro g
    have a := g (P-1) (by omega) (by omega)
    have b := g 0 le_rfl p
    constructor <;> nlinarith
  · rintro ⟨a,b⟩ k x y
    constructor <;> nlinarith

theorem nodeCount (R S H N B : ℕ) (pr : 1≤R) (s : S≤B) (h : 2≤H)
    (n : N=S*H) : N ≤ 2*B*((H-1)*R) := by
  calc
    N = S*H := n
    _ ≤ B*(2*(H-1)*R) := Nat.mul_le_mul s (le_trans (by omega : H ≤ 2*(H-1)) (Nat.le_mul_of_pos_right _ pr))
    _ = _ := by ring

theorem tail (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (step : ∀ l, f l ≤ c * f (l+1)) (l j : ℕ) :
    f l ≤ c^j * f (l+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply ih.trans
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (step _) (pow_nonneg hc _)

theorem head (f : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (step : ∀ l, f (l+1) ≤ u * f l) (k j : ℕ) :
    f (k+j) ≤ u^j * f k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (step _).trans (mul_le_mul_of_nonneg_left ih hu)

theorem budget (N B b : ℕ) (pb : 1 ≤ B) :
    (2*b+1)*(2*B^2)*((2*B^2+1)*B)*N*(2*B^2) ≤ 12*(2*b+1)*N*B^7 := by
  have h : 2*B^2+1≤3*B^2 := by nlinarith
  calc
    _ ≤ (2*b+1)*(2*B^2)*((3*B^2)*B)*N*(2*B^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B h)))
    _ = _ := by ring

end Growing126
