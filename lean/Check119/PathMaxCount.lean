import Check119.PathMaxPeo
import Mathlib.Data.Nat.Log
namespace Path119
open Finset
open scoped Classical
variable {n : ℕ}

def insertPerm (a b : Fin (n+1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' a).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' b).symm)

@[simp] theorem insert_here (a b : Fin (n+1)) (τ : Equiv.Perm (Fin n)) :
    insertPerm a b τ a = b := by
  simp [insertPerm]

@[simp] theorem insert_other (a b : Fin (n+1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertPerm a b τ (a.succAbove i) = b.succAbove (τ i) := by
  simp [insertPerm]

theorem sum_perm (a : Fin (n+1)) (g : Equiv.Perm (Fin (n+1)) → ℕ) :
    ∑ σ, g σ = ∑ b, ∑ τ, g (insertPerm a b τ) := by
  let f := fun z : Fin (n+1) × Equiv.Perm (Fin n) => insertPerm a z.1 z.2
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Fintype.card_perm,Nat.factorial_succ]⟩
    rintro ⟨b,τ⟩ ⟨c,σ⟩ e
    change insertPerm a b τ = insertPerm a c σ at e
    have eq : b = c := by simpa using DFunLike.congr_fun e a
    subst c
    congr 1
    apply Equiv.ext;intro i
    apply Fin.succAbove_right_injective (p:=b)
    simpa using DFunLike.congr_fun e (a.succAbove i)
  exact ((Fintype.sum_equiv (Equiv.ofBijective f bij) (fun x => g (f x)) g
    (fun _ => rfl)).symm).trans (Fintype.sum_prod_type _)

theorem count_worst (n : ℕ) :
    (univ.filter (fun τ : Equiv.Perm (Fin (n+1)) => C τ = 2^(n+1) ∧
      L τ = 2^(n+1) + (n+1) - 1)).card = n.factorial := by
  rw [card_filter,sum_perm 0]
  have h (b : Fin (n+1)) : (b.val + 1 = n + 1) ↔ b = Fin.last n := by simp [Fin.ext_iff]
  simp only [C_max,L_max,insert_here,h,and_self]
  simp [Fintype.card_perm]

theorem insert_last (b : Fin (n+1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertPerm (Fin.last n) b τ i.castSucc = b.succAbove (τ i) := by
  simpa only [Fin.succAbove_last] using insert_other (Fin.last n) b τ i

theorem peo_last (b : Fin (n+1)) (τ : Equiv.Perm (Fin n)) :
    Peo (insertPerm (Fin.last n) b τ) ↔ (b = 0 ∨ b = Fin.last n) ∧ Peo τ := by
  let σ := insertPerm (Fin.last n) b τ
  have last : σ (Fin.last n) = b := insert_here _ _ _
  constructor
  · intro h
    constructor
    · by_contra! bad
      obtain ⟨i,hi⟩ := σ.surjective 0
      obtain ⟨j,hj⟩ := σ.surjective (Fin.last n)
      change Peo σ at h
      exact h i j (Fin.last n) (Fin.lt_last_iff_ne_last.mpr (fun e => bad.1 (by rw [←last,←e,hi])))
        (Fin.lt_last_iff_ne_last.mpr (fun e => bad.2 (by rw [←last,←e,hj,e])))
        (by rw [hi,last];exact lt_of_le_of_ne (Fin.zero_le _) bad.1.symm)
        (by rw [hj,last];exact Fin.lt_last_iff_ne_last.mpr bad.2)
    intro i j k a d e f
    apply h i.castSucc j.castSucc k.castSucc a d <;>
      simpa only [insert_last,Fin.succAbove_lt_succAbove_iff]
  rintro ⟨hb,h⟩ i j k a d e f
  induction k using Fin.lastCases with
  | last =>
    rw [insert_here] at e f
    rcases hb with rfl|rfl
    · exact (Fin.zero_le _).not_gt e
    exact (Fin.le_last _).not_gt f
  | cast k =>
    induction i using Fin.lastCases with
    | last => exact (Fin.le_last _).not_gt a
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (Fin.le_last _).not_gt d
      | cast j =>
        simp only [insert_last,Fin.succAbove_lt_succAbove_iff] at e f
        exact h i j k a d e f

theorem peo_extend (τ : Equiv.Perm (Fin (n+1))) (f : ℕ → ℕ) :
    (∑ b : Fin (n+2), if Peo (insertPerm (Fin.last _) b τ) then
      f ((insertPerm (Fin.last _) b τ 0).val) else 0) =
      (if Peo τ then f (τ 0).val else 0) + (if Peo τ then f ((τ 0).val+1) else 0) := by
  let g := fun b : Fin (n+2) =>
    if Peo (insertPerm (Fin.last _) b τ) then f ((insertPerm (Fin.last _) b τ 0).val) else 0
  have ne : (0 : Fin (n+2)) ≠ Fin.last _ := by simp [Fin.ext_iff]
  have e : ∑ b, g b = ∑ b ∈ ({Fin.last _,0} : Finset (Fin (n+2))), g b := by
    symm
    apply sum_subset (subset_univ _)
    intro b _ hb
    simp only [mem_insert,mem_singleton,not_or] at hb
    simp [g,peo_last,hb.1,hb.2]
  rw [show _ = _ from e,sum_pair ne.symm]
  have z (b) : insertPerm (Fin.last _) b τ 0 = b.succAbove (τ 0) := insert_last b τ 0
  simp only [g,peo_last,z,Fin.succAbove_last,Fin.succAbove_zero,Fin.coe_castSucc,Fin.val_succ]
  simp

theorem peo_weight (n : ℕ) (f : ℕ → ℕ) :
    (∑ τ : Equiv.Perm (Fin (n+1)), if Peo τ then f (τ 0).val else 0) =
      ∑ k ∈ range (n+1), n.choose k * f k := by
  induction n generalizing f with
  | zero =>
    have h (τ : Equiv.Perm (Fin 1)) : Peo τ := fun i _ k a => by omega
    simp [h]
  | succ n ih =>
    rw [sum_perm (Fin.last _),sum_comm]
    simp_rw [peo_extend,sum_add_distrib]
    rw [ih f,ih (fun k => f (k+1))]
    simpa using (sum_choose_succ_mul (fun k _ => f k) n).symm

theorem peo_count (n : ℕ) :
    (univ.filter (fun τ : Equiv.Perm (Fin (n+1)) => Peo τ)).card = 2^n := by
  rw [card_filter]
  simpa [sum_boole] using (peo_weight n (fun _ => 1)).trans (by simp [Nat.sum_range_choose] :
    (∑ k ∈ range (n+1), n.choose k * 1) = 2^n)

theorem peo_count_first (n k : ℕ) :
    (univ.filter (fun τ : Equiv.Perm (Fin (n+1)) => Peo τ ∧ (τ 0).val = k)).card =
      n.choose k := by
  rw [card_filter]
  have e := peo_weight n (fun i => if i = k then 1 else 0)
  simp only [←ite_and,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range] at e
  rw [e]
  split
  · rfl
  exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem budget_iff {n B : ℕ} (τ : Equiv.Perm (Fin n)) (h : 0 < B) :
    C τ ≤ B ↔ height τ ≤ min n (Nat.log 2 B) := by
  rw [le_min_iff, and_iff_right (height_le τ),Nat.le_log_iff_pow_le (by decide) h.ne']
  rfl

theorem peo_budget (n B : ℕ) (h : 0 < B) :
    (univ.filter (fun τ : Equiv.Perm (Fin (n+1)) => Peo τ ∧ C τ ≤ B)).card =
      ∑ k ∈ range (min (n+1) (Nat.log 2 B)), n.choose k := by
  let m := min (n+1) (Nat.log 2 B)
  have cond (τ : Equiv.Perm (Fin (n+1))) :
      (Peo τ ∧ C τ ≤ B) ↔ Peo τ ∧ (τ 0).val < m := by
    apply and_congr_right
    intro pe
    rw [budget_iff τ h,peo_height τ pe]
    exact Iff.rfl
  have eq : (range (n+1)).filter (· < m) = range m := by
    ext k
    simp [m]
  have e := peo_weight n (fun i => if i < m then 1 else 0)
  simp only [←ite_and,mul_ite,mul_one,mul_zero] at e
  rw [←sum_filter (s:=range (n+1)),eq] at e
  rw [card_filter]
  simp_rw [cond]
  exact e
end Path119
#print axioms Path119.insert_here
#print axioms Path119.insert_other
#print axioms Path119.sum_perm
#print axioms Path119.count_worst
#print axioms Path119.insert_last
#print axioms Path119.peo_last
#print axioms Path119.peo_extend
#print axioms Path119.peo_weight
#print axioms Path119.peo_count
#print axioms Path119.peo_count_first
#print axioms Path119.budget_iff
#print axioms Path119.peo_budget
