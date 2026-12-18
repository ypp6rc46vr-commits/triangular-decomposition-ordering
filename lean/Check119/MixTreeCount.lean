import Check119.MixTreePrefix
namespace Mix119
open Finset Equiv
noncomputable section
variable {V : Type} [DecidableEq V] {n : ℕ} [NeZero n]

def Uniform (σ : Order n) (X : Finset (Row n V)) (f : ℕ → ℕ) :=
  ∀ k < n, ∀ p ∈ nodes σ X k, (nextVals σ X k p).card = f k
def Charge (σ : Order n) (X : Finset (Row n V)) (m : ℕ → ℝ) :=
  ∀ k < n, ∀ p ∈ nodes σ X k, ((nextVals σ X k p).card:ℝ) ≤ m k

variable {σ : Order n} {X Y : Finset (Row n V)} {f : ℕ → ℕ} {m : ℕ → ℝ}

theorem full (hx : X.Nonempty) (u : Uniform σ X f) :
    X.card = ∏ k ∈ range n, f k := by
  have h (j : ℕ) (le : j ≤ n) : (nodes σ X j).card = ∏ k ∈ range j, f k := by
    induction j with
    | zero => simp [first σ hx]
    | succ j ih =>
      rw [countStep,prod_range_succ,← ih (by omega)]
      rw [sum_congr rfl (u j le),sum_const,smul_eq_mul]
  rw [← last σ X]
  exact h n le_rfl

theorem positive (hy : Y.Nonempty) (c : Charge σ Y m) (k : ℕ) (hk : k < n) : 1 ≤ m k := by
  obtain ⟨x,hx⟩ := hy
  have p : (nextVals σ Y k (pref σ x k)).Nonempty :=
    ⟨_,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
  exact le_trans (by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr p))
    (c k hk _ (mem_image.mpr ⟨x,hx,rfl⟩))

theorem pruned (hy : Y.Nonempty) (c : Charge σ Y m) :
    (Y.card:ℝ) ≤ ∏ k ∈ range n, m k := by
  have h (j : ℕ) (le : j ≤ n) : ((nodes σ Y j).card:ℝ) ≤ ∏ k ∈ range j, m k := by
    induction j with
    | zero => simp [first σ hy]
    | succ j ih =>
      rw [countStep,Nat.cast_sum,prod_range_succ]
      calc
        _ ≤ ∑ _p ∈ nodes σ Y j, m j := sum_le_sum (c j le)
        _ = ((nodes σ Y j).card:ℝ) * m j := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith [positive hy c j le])
  rw [← last σ Y]
  exact h n le_rfl

theorem cap (u : Uniform σ X f) (s : Y ⊆ X) (c : Charge σ Y m) :
    Charge σ Y (fun i => min (f i:ℝ) (m i)) := by
  intro k hk p hp
  have e : (nextVals σ Y k p).card ≤ (nextVals σ X k p).card :=
    card_le_card (image_mono _ (filter_subset_filter _ s))
  rw [u k hk p (image_mono _ s hp)] at e
  exact le_min (by exact_mod_cast e) (c k hk p hp)

theorem factor (hx : X.Nonempty) (u : Uniform σ X f) (k : ℕ) (hk : k < n) :
    1 ≤ (f k:ℝ) :=
  positive (σ:=σ) hx (m:=fun i => (f i:ℝ)) (fun i hi p hp => by rw [u i hi p hp]) k hk
end
end Mix119
#print axioms Mix119.full
#print axioms Mix119.positive
#print axioms Mix119.pruned
#print axioms Mix119.cap
#print axioms Mix119.factor
