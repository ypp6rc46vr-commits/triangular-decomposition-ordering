import Check119.FnOptLift

namespace FnOpt119
open Finset
open scoped Classical
variable {V : Type} (q : V → ℕ) (hq : ∀ v, 2 ≤ q v)

section RingCost
include hq

theorem sum_le_weight (s : Finset V) :
    ∑ v ∈ s, q v ≤ ∏ v ∈ s, q v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    rcases s.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simp
    have k : 2 ≤ ∏ b ∈ s, q b := (hq b).trans (atom_le q hq hb)
    nlinarith [hq a]

theorem F4_cycle (s : Finset V) (b : V) (hb : b ∈ s) :
    2 * (∑ v ∈ s.erase b, q v) ≤ ∏ v ∈ s, q v := by
  rw [←mul_prod_erase _ q hb]
  exact Nat.mul_le_mul (hq b) (sum_le_weight q hq _)

theorem M3_rest (b : V) (s : Finset V) (largest : ∀ v ∈ s, q v ≤ q b) :
    3 * (∑ v ∈ s, q v) ≤ q b * (∏ v ∈ s, q v) + 2 * s.card + 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    have m := largest v (mem_insert_self _ _)
    have low := hq v
    specialize ih (fun i hi => largest i (mem_insert_of_mem hi))
    rw [sum_insert hv,prod_insert hv,card_insert_of_notMem hv]
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp only [sum_empty,prod_empty,card_empty]
      by_cases h : q b = 2
      · rw [h,show q v = 2 by omega]
        decide
      have k : 3 ≤ q b := by omega
      nlinarith
    have e : 2 ≤ ∏ u ∈ s, q u := (hq a).trans (atom_le q hq ha)
    have g : 4 ≤ q b * ∏ u ∈ s, q u := Nat.mul_le_mul (hq b) e
    have inc := Nat.mul_le_mul g (le_refl (q v - 1))
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at inc
    nlinarith [mul_le_mul_of_nonneg_right g (Nat.zero_le (q v - 1)),
      Nat.sub_add_cancel (show 1 ≤ q v by omega)]

theorem M3_cycle (s : Finset V) (b : V) (hb : b ∈ s)
    (largest : ∀ v ∈ s, q v ≤ q b) :
    3 * (∑ v ∈ s.erase b, q v) ≤ (∏ v ∈ s, q v) + 2 * s.card - 1 := by
  have h := M3_rest q hq b (s.erase b) fun v hv => largest v (mem_erase.mp hv).2
  rw [mul_prod_erase _ _ hb] at h
  have := card_erase_add_one hb
  omega

end RingCost

def base (s : Finset V) : ℕ := (∏ v ∈ s, q v) + 2 * s.card - 1

theorem cycle_cost (s : Finset V) (b : V) (hb : b ∈ s) :
    (∏ v ∈ s, q v) + 1 + (∑ v ∈ s.erase b, (q v + 2)) =
      base q s + ∑ v ∈ s.erase b, q v := by
  have := card_erase_add_one hb
  simp only [base,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

theorem self_loop (v : V) :
    base q {v} + (∑ u ∈ ({v} : Finset V).erase v, q u) = q v + 1 := by
  simp [base]

variable {A : Type} [Fintype A] (s : A → Finset V) (b : A → V) (cy tree : Finset A)

noncomputable def extra (a : A) : ℕ :=
  if a ∈ cy then ∑ v ∈ (s a).erase (b a), q v else if a ∈ tree then 1 else 0
noncomputable def total := ∑ a, (base q (s a) + extra q s b cy tree a)
def mass := ∑ a, (s a).card
def value (a : A) := ∏ v ∈ s a, q v

omit [Fintype A] in
theorem select_largest (ne : ∀ a, (s a).Nonempty) :
    ∃ d : A → V, ∀ a, d a ∈ s a ∧ ∀ v ∈ s a, q v ≤ q (d a) := by
  choose d hd using fun a => exists_max_image (s a) q (ne a)
  exact ⟨d,hd⟩

theorem base_sum (ne : ∀ a, (s a).Nonempty) :
    (∑ a, base q (s a)) = mass s + low (mass s) (value q s) := by
  have m : Fintype.card A ≤ mass s := by
    have e := sum_le_sum (s:=univ) (fun a _ => show 1 ≤ (s a).card from card_pos.mpr (ne a))
    simpa [mass] using e
  have e (a : A) : base q (s a) + 1 = value q s a + 2 * (s a).card := by
    have := card_pos.mpr (ne a)
    unfold value base
    omega
  have h := sum_congr (s₁:=univ) rfl fun a _ => e a
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,←mul_sum] at h
  unfold low mass at *
  omega

omit [Fintype A] in
theorem local_cost (one : ∀ a ∉ cy, (s a).card = 1) (a : A) (ha : a ∉ cy) :
    base q (s a) + extra q s b cy tree a = value q s a + (if a ∈ tree then 2 else 1) := by
  simp [base,extra,ha,value,one a ha]
  split <;>omega

theorem ratio (ne : ∀ a, (s a).Nonempty) (k : ℕ)
    (per : ∀ a, k * extra q s b cy tree a ≤ base q (s a)) :
    k * total q s b cy tree ≤ (k+1) * (mass s + low (mass s) (value q s)) := by
  have h := sum_le_sum (s:=univ) fun a _ => per a
  rw [←mul_sum] at h
  rw [←base_sum _ _ ne,total,sum_add_distrib,mul_add,add_mul,one_mul]
  omega

include hq in
omit [Fintype A] in
theorem tree_ratio (ne : ∀ a, (s a).Nonempty) (a : A) (ha : a ∉ cy) :
    3 * extra q s b cy tree a ≤ base q (s a) := by
  obtain ⟨v,hv⟩ := ne a
  have h := (hq v).trans (atom_le q hq hv)
  have p := card_pos.mpr (ne a)
  rw [extra,if_neg ha,base]
  split <;>omega

include hq in
theorem M3 (ne : ∀ a, (s a).Nonempty) (pick : ∀ a ∈ cy, b a ∈ s a)
    (mx : ∀ a ∈ cy, ∀ v ∈ s a, q v ≤ q (b a)) :
    3 * total q s b cy tree ≤ 4 * (mass s + low (mass s) (value q s)) := by
  apply ratio _ _ _ _ _ ne 3
  intro a
  by_cases h : a ∈ cy
  · rw [extra,if_pos h]
    exact M3_cycle q hq (s a) (b a) (pick a h) (mx a h)
  exact tree_ratio q hq s b cy tree ne a h

include hq in
theorem F4 (ne : ∀ a, (s a).Nonempty) (pick : ∀ a ∈ cy, b a ∈ s a) :
    2 * total q s b cy tree ≤ 3 * (mass s + low (mass s) (value q s)) := by
  apply ratio _ _ _ _ _ ne 2
  intro a
  by_cases h : a ∈ cy
  · rw [extra,if_pos h,base]
    have p := card_pos.mpr (ne a)
    have := F4_cycle q hq (s a) (b a) (pick a h)
    omega
  have := tree_ratio q hq s b cy tree ne a h
  omega

theorem compare_optimum {T U Tstar k D : ℕ} (construction : T ≤ U) (bound : k * U ≤ (k+1)*D)
    (lower : D ≤ Tstar) : k * T ≤ (k+1) * Tstar :=
  (Nat.mul_le_mul_left _ construction).trans (bound.trans (Nat.mul_le_mul_left _ lower))

section Lift
variable [Fintype V] (β : V → A)
noncomputable def groups (a : A) := univ.filter fun v => β v = a

theorem mass_groups : mass (groups β) = Fintype.card V := by
  simpa [groups,mass] using sum_fiberwise univ β (fun _ => (1:ℕ))

omit [Fintype A] in
theorem groups_value : value q (groups β) = weight β q := rfl
end Lift
end FnOpt119
#print axioms FnOpt119.sum_le_weight
#print axioms FnOpt119.F4_cycle
#print axioms FnOpt119.M3_rest
#print axioms FnOpt119.M3_cycle
#print axioms FnOpt119.cycle_cost
#print axioms FnOpt119.self_loop
#print axioms FnOpt119.select_largest
#print axioms FnOpt119.base_sum
#print axioms FnOpt119.local_cost
#print axioms FnOpt119.ratio
#print axioms FnOpt119.tree_ratio
#print axioms FnOpt119.M3
#print axioms FnOpt119.F4
#print axioms FnOpt119.compare_optimum
#print axioms FnOpt119.mass_groups
#print axioms FnOpt119.groups_value
