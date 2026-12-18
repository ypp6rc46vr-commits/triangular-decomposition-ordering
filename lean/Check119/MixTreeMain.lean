import Check119.MixTreeProduct
namespace Mix119
open Finset Equiv
noncomputable section
variable {V : Type} [DecidableEq V] {n : ℕ} [NeZero n]
variable {B : Type} [Fintype B] [Nonempty B]

def peak (n : ℕ) [NeZero n] (v : ℕ → ℝ) : ℝ := (range n).sup' ⟨0,mem_range.mpr (NeZero.pos n)⟩ v
def Lstar (Ω : Finset (Order n)) (o : Ω.Nonempty) (f : Order n → ℕ → ℕ) :=
  Ω.inf' o (fun σ => ∑ k ∈ range n, (f σ k:ℝ))
def Cstar (Ω : Finset (Order n)) (o : Ω.Nonempty) (f : Order n → ℕ → ℕ) :=
  Ω.inf' o (fun σ => peak n (fun k => f σ k))

omit [NeZero n] [Nonempty B] in
theorem unionMass (X : Finset (Row n V)) (Y : B → Finset (Row n V)) :
    mass X (univ.biUnion Y) ≤ ∑ b, mass X (Y b) := by
  simp only [mass,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)

omit [Nonempty B] in
theorem combine (a s t : B → ℝ) (r L C β : ℝ) (lo : r ≤ L) (cp : 0 ≤ C)
    (u : β ≤ ∑ b, a b)
    (x : ∀ b, a b * L + r*(1-a b) ≤ s b) (y : ∀ b, a b * C ≤ t b) :
    β * L + r * (Fintype.card B - β) ≤ ∑ b, s b ∧ β * C ≤ ∑ b, t b := by
  constructor
  · apply le_trans _ (sum_le_sum (s:=univ) (fun b _ => x b))
    rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr lo)]
  apply le_trans _ (sum_le_sum (s:=univ) (fun b _ => y b))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right u cp

omit [Nonempty B] in
theorem M1 (X : Finset (Row n V)) (hx : X.Nonempty)
    (Ω : Finset (Order n)) (o : Ω.Nonempty) (f : Order n → ℕ → ℕ)
    (u : ∀ σ ∈ Ω, Uniform σ X (f σ))
    (Y : B → Finset (Row n V)) (hy : ∀ b, (Y b).Nonempty) (s : ∀ b, Y b ⊆ X)
    (σ : B → Order n) (d : ∀ b, σ b ∈ Ω)
    (m : B → ℕ → ℝ) (c : ∀ b, Charge (σ b) (Y b) (m b)) :
    let β := mass X (univ.biUnion Y)
    β * Lstar Ω o f + (n-1:ℝ)*(Fintype.card B - β) ≤ ∑ b, ∑ i ∈ range n, m b i ∧
    β * Cstar Ω o f ≤ ∑ b, peak n (m b) := by
  intro β
  have p (b) : 0 ≤ mass X (Y b) := by unfold mass;positivity
  have j := fun b => branch (hy b) (s b) (u _ (d b)) (c b)
  apply combine _ _ _ _ _ _ _ _ _ (unionMass X Y)
  · intro b
    have e : Lstar Ω o f ≤ ∑ k ∈ range n, (f (σ b) k:ℝ) := inf'_le _ (d b)
    exact (add_le_add_right (mul_le_mul_of_nonneg_left e (p b)) _).trans (j b).1
  · intro b
    have e : Cstar Ω o f ≤ peak n (fun k => f (σ b) k) := inf'_le _ (d b)
    refine (mul_le_mul_of_nonneg_left e (p b)).trans ?_
    obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup' (s:=range n) ⟨0,mem_range.mpr (NeZero.pos n)⟩ (fun k => (f (σ b) k:ℝ))
    unfold peak
    rw [eq]
    exact ((j b).2 i (mem_range.mp hi)).trans (le_sup' (m b) hi)
  · apply le_inf'
    intro a ha
    have g := sum_le_sum (s:=range n) (fun i hi => factor hx (u a ha) i (mem_range.mp hi))
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at g
    linarith
  · apply le_inf'
    intro a _
    exact (show 0 ≤ (f a 0:ℝ) by positivity).trans (le_sup' (fun k => (f a k:ℝ)) (mem_range.mpr (NeZero.pos n)))
end
end Mix119
#print axioms Mix119.unionMass
#print axioms Mix119.combine
#print axioms Mix119.M1
