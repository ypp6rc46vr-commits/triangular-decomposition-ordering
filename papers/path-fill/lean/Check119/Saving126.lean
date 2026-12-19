import Check119.PathCost126
namespace Saving126

theorem last (A B C u : ℝ) :
    (A*(2*u+2)^2+B*(2*u+2)+C) - (A*(2*u+1)^2+B*(2*u+1)+C) =
    4*A*u+(3*A+B) := by ring

theorem two {A B : ℝ} (h : 0 < A*B) : 4*A ≠ 0 ∧ 3*A+B ≠ 0 := by
  constructor
  · intro he;have : A=0 := by linarith
    simp [this] at h
  · intro he; rw [show B = -3*A by linarith] at h; nlinarith [sq_nonneg A]

theorem remedy {w n y : ℝ} (hy : w*y^2=2*n) (r : ℝ) :
    (w*r^3/3-2*n*r) + 4*n*y/3 = w*(r-y)^2*(r+2*y)/3 := by
  rw [show n = w*y^2/2 by linarith]
  ring

theorem unique {w n y r : ℝ} (hw : 0<w) (hy : 0<y) (hr : 0≤r)
    (eq : w*y^2=2*n) (ne : r ≠ y) :
    -(4*n*y/3) < w*r^3/3-2*n*r := by
  have hs : 0 < (r-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  have : 0 < w*(r-y)^2*(r+2*y)/3 := by positivity
  linarith [remedy eq r]

open PathCost126
def run (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | r+1 => next 2 (run f r)

theorem cubic (f : ℕ → ℝ) (h : f 1 = 2) (r : ℕ) :
    run f r 1 = 2 ∧
    run f r 2 = f 2 + 2*r ∧
    run f r 3 = f 3 + r*f 2 + r*(r-1:ℝ) ∧
    run f r 4 = f 4 + r*f 3 + r*(r-1:ℝ)/2*f 2 + r*(r-1:ℝ)*(r-2:ℝ)/3 := by
  induction r with
  | zero => simp [run,h]
  | succ r ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp [run,next,Finset.sum_range_succ,a,b,c,d]
    all_goals repeat' first | constructor | ring

theorem horizon {r p : ℝ} (hr : 0 < r) (h : r^3 ≤ p*r) : r^2 ≤ p := by
  exact le_of_mul_le_mul_right (by linarith) hr

theorem linear {c : ℝ} (hc : 0 < c) (hu : c < 8/17) :
    (1-2*c)^2 + 9*c^2/2 < 1 := by nlinarith
end Saving126
