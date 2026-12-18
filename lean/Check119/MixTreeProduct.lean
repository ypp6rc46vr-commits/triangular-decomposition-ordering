import Check119.MixTreeCount
namespace Mix119
open Finset Equiv
noncomputable section
variable {V : Type} [DecidableEq V] {n : ℕ} [NeZero n]

theorem expand (a : ℕ → ℝ) (j : ℕ) (h : ∀ i < j, 1 ≤ a i) :
    ∑ i ∈ range j, (a i - 1) ≤ (∏ i ∈ range j, a i) - 1 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hn (i) (hi : i ∈ range k) : 0 ≤ a i - 1 :=
      sub_nonneg.mpr (h _ ((mem_range.mp hi).trans (Nat.lt_succ_self _)))
    specialize ih (fun i hi => h i (by omega))
    have p := (sum_nonneg hn).trans ih
    rw [sum_range_succ,prod_range_succ]
    nlinarith [mul_nonneg p (sub_nonneg.mpr (h k (by omega)))]

theorem costs (j : ℕ) (α : ℝ) (ha : 0 ≤ α) (f m a : ℕ → ℝ)
    (large : ∀ i < j, 1 ≤ a i)
    (prod : α * (∏ i ∈ range j, a i) ≤ 1)
    (cheap : ∀ i < j, 1 ≤ min (f i) (m i))
    (match' : ∀ i < j, a i * min (f i) (m i) = f i) :
    α * (∑ i ∈ range j, f i) + (j-1:ℝ)*(1-α) ≤ ∑ i ∈ range j, m i ∧
    ∀ i < j, α * f i ≤ m i := by
  have ex := expand a j large
  have low (i) (hi : i < j) : α*a i ≤ 1 := by
    have k : a i - 1 ≤ ∑ t ∈ range j, (a t - 1) := single_le_sum
      (f:=fun t => a t-1) (fun t h => sub_nonneg.mpr (large t (mem_range.mp h))) (mem_range.mpr hi)
    exact (mul_le_mul_of_nonneg_left (by linarith) ha).trans prod
  have e (i) (hi : i < j) : α*f i + (1-α*a i) ≤ m i := by
    have q := mul_nonneg (sub_nonneg.mpr (cheap i hi)) (sub_nonneg.mpr (low i hi))
    have v := congrArg (α * ·) (match' i hi)
    nlinarith [min_le_right (f i) (m i)]
  refine ⟨?_,fun i hi => by linarith [e i hi,low i hi]⟩
  have r := sum_le_sum (s:=range j) (fun i hi => e i (mem_range.mp hi))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at r ex
  nlinarith [mul_le_mul_of_nonneg_left ex ha]

variable {σ : Order n} {X Y : Finset (Row n V)} {f : ℕ → ℕ} {m : ℕ → ℝ}

def mass (X Y : Finset (Row n V)) := (Y.card:ℝ) / X.card

theorem branch (hy : Y.Nonempty) (s : Y ⊆ X) (u : Uniform σ X f) (c : Charge σ Y m) :
    mass X Y * (∑ k ∈ range n, (f k:ℝ)) + (n-1:ℝ)*(1-mass X Y) ≤ ∑ k ∈ range n, m k ∧
    ∀ i < n, mass X Y * f i ≤ m i := by
  let w := fun i => min (f i:ℝ) (m i)
  have l := cap u s c
  have ge (i) (hi : i < n) : 1 ≤ w i := positive hy l i hi
  have p (i) (hi : i < n) : 0 < w i := zero_lt_one.trans_le (ge i hi)
  have r : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr (hy.mono s)
  have t : 0 < (∏ i ∈ range n, w i) := prod_pos fun i hi => p i (mem_range.mp hi)
  apply costs n _ (by unfold mass;positivity) _ _ (fun i => (f i:ℝ)/w i)
  · exact fun i hi => (one_le_div (p i hi)).mpr (min_le_left _ _)
  · rw [prod_div_distrib,← Nat.cast_prod,← full (hy.mono s) u,mass,← mul_div_assoc,div_mul_cancel₀ _ r.ne']
    exact (div_le_one t).mpr (pruned hy l)
  · exact ge
  · exact fun i hi => div_mul_cancel₀ _ (p i hi).ne'
end
end Mix119
#print axioms Mix119.expand
#print axioms Mix119.costs
#print axioms Mix119.branch
