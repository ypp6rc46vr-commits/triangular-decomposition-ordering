import Check119.CyB
namespace Path119
open Finset
def grid (i b : ℕ) : ℚ := 1 + (b:ℚ)/2^i
def value (a i : ℕ) := grid i (a % 2^i)
def Solves (n : ℕ) (x : ℕ → ℂ) := x 0 = 1 ∧ ∀ i < n,
  (2*x (i+1)-x i-1)*(2*x (i+1)-x i-2)=0

theorem grid_pos (i b : ℕ) : 0 < grid i b := by unfold grid;positivity
theorem grid_inj (i : ℕ) : Function.Injective (grid i) := by
  intro a b h
  unfold grid at h
  exact_mod_cast (div_left_inj' (show (2:ℚ)^i ≠ 0 by positivity)).mp (add_left_cancel h)

theorem eq_val {a b i : ℕ} : value a i = value b i ↔ a%2^i = b%2^i :=
  (grid_inj i).eq_iff

theorem restrict {a b i k : ℕ} (h : i ≤ k) (e : value a k = value b k) :
    value a i = value b i := by
  have d := pow_dvd_pow (2:ℕ) h
  rw [eq_val,←Nat.mod_mod_of_dvd a d,← Nat.mod_mod_of_dvd b d,eq_val.mp e]

theorem step (i b c : ℕ) :
    2*(grid (i+1) (b+2^i*c) : ℂ)-(grid i b : ℂ) = 1+c := by
  unfold grid
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem valid (a n : ℕ) : Solves n (fun i => value a i) := by
  refine ⟨by simp [value,grid,Nat.mod_one],fun i _ => ?_⟩
  let b := a % 2^(i+1)
  have l : b / 2^i < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,←pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have e : 2 * (value a (i+1) : ℂ) - (value a i : ℂ) = 1 + (b/2^i : ℕ) := by
    have p := step i (b%2^i) (b/2^i)
    rw [Nat.mod_add_div,show b % 2^i = a%2^i from Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))] at p
    exact p
  rw [e]
  rcases (show ∀ d : ℕ, d < 2 → d = 0 ∨ d = 1 from by omega) _ l with z|z <;> rw [z] <;> norm_num

theorem solve (n : ℕ) (x : ℕ → ℂ) (h : Solves n x) :
    ∃! a : Fin (2^n), ∀ i ≤ n, x i = (value a.val i : ℂ) := by
  suffices ∃ b < 2^n, ∀ i ≤ n, x i = (value b i : ℂ) by
    obtain ⟨b,hb,e⟩ := this
    refine ⟨⟨b,hb⟩,e,fun a f => Fin.ext ?_⟩
    have z := eq_val.mp (Rat.cast_injective (α:=ℂ) ((f n le_rfl).symm.trans (e n le_rfl)))
    simpa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt hb] using z
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    intro i hi
    simp [Nat.eq_zero_of_le_zero hi,h.1,value,grid]
  | succ n ih =>
    obtain ⟨b,hb,e⟩ := ih ⟨h.1,fun i hi => h.2 i (by omega)⟩
    obtain ⟨c,hc,t⟩ : ∃ c : ℕ,c ≤ 1 ∧ 2*x (n+1)-x n = 1+c := by
      rcases mul_eq_zero.mp (h.2 n (by omega)) with z|z
      · exact ⟨0,by omega,by simpa using sub_eq_zero.mp z⟩
      · exact ⟨1,by omega,by rw [sub_eq_zero.mp z];norm_num⟩
    let a := b+2^n*c
    have ha : a < 2^(n+1) := by
      rw [pow_succ];unfold a
      have := Nat.mul_le_mul_left (2^n) hc
      omega
    refine ⟨a,ha,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|l
    · have u := e n le_rfl
      rw [value,Nat.mod_eq_of_lt hb] at u
      rw [value,Nat.mod_eq_of_lt ha]
      apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
      exact sub_left_inj.mp (by rw [←u,t, u];exact (step n b c).symm : 2*x (n+1)-↑(grid n b) = 2*↑(grid (n+1) a)-↑(grid n b))
    · rw [e i (by omega),restrict (a:=a) (b:=b) (i:=i) (k:=n) (by omega)
        (eq_val.mpr (Nat.add_mul_mod_self_left b (2^n) c))]
end Path119
#print axioms Path119.valid
#print axioms Path119.solve
