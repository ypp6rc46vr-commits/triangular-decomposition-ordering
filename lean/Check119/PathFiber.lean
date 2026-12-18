import Check119.PathGrid
import Check119.PathMax
namespace Path119
open Finset
variable {n : ℕ}

def Prefix (τ : Equiv.Perm (Fin n)) (k a b : ℕ) :=
  ∀ i : Fin n, i.val < k → value a ((τ i).val+1) = value b ((τ i).val+1)

theorem prefix_iff (τ : Equiv.Perm (Fin n)) (k a b : ℕ) :
    Prefix τ k a b ↔ value a (depth τ k) = value b (depth τ k) := by
  refine ⟨fun h => ?_,fun e i hi => restrict (le_depth τ i hi) e⟩
  by_cases t : (univ.filter fun i : Fin n => i.val < k).Nonempty
  · obtain ⟨i,hi,e⟩ := sup_mem_of_nonempty (f:=fun i => (τ i).val+1) t
    unfold depth
    rw [← e]
    exact h i (mem_filter.mp hi).2
  · simp [depth,not_nonempty_iff_eq_empty.mp t,value,Nat.mod_one]

def digit (u a c : ℕ) := a%2^u + 2^u*c
def root (u v a c : ℕ) := value (digit u a c) v
def fiber (u v a : ℕ) := (range (2^(v-u))).image (root u v a)

theorem digit_lt {u v c : ℕ} (a : ℕ) (h : c < 2^(v-u)) :
    digit u a c < 2^(max u v) := by
  have l := Nat.mul_le_mul_left (2^u) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ,←pow_add,show u+(v-u)=max u v by omega] at l
  unfold digit
  rw [add_comm]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by positivity)) _) l

theorem digit_prefix (u a c : ℕ) : value (digit u a c) u = value a u := by
  rw [eq_val,digit,Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem fiber_size (u v a : ℕ) : (fiber u v a).card = 2^(v-u) := by
  unfold fiber
  rw [card_image_of_injOn,card_range]
  intro c hc d hd e
  have h := digit_lt a (mem_range.mp hc)
  have k := digit_lt a (mem_range.mp hd)
  have t : value (digit u a c) (max u v) = value (digit u a d) (max u v) := by
    rcases max_choice u v with z|z
    · rw [z,digit_prefix,digit_prefix]
    · rw [z];exact e
  rw [eq_val,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] at t
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^u) (Nat.add_left_cancel t)

theorem fiber_mem {u v a b : ℕ} (e : value a u = value b u) : value b v ∈ fiber u v a := by
  let z := b % 2^(max u v)
  have h : z/2^u < 2^(v-u) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,show v-u+u=max u v by omega]
    exact Nat.mod_lt _ (by positivity)
  refine mem_image.mpr ⟨_,mem_range.mpr h,?_⟩
  have t : digit u a (z/2^u) = z := by
    rw [digit,eq_val.mp e,←show z%2^u = b%2^u from
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (le_max_left _ _)),Nat.mod_add_div]
  rw [root,t,eq_val]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (le_max_right _ _))

theorem P1 (τ : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin (2^n)) :
    let s := fiber (depth τ i.val) ((τ i).val+1) a.val
    s.card = 2^(jump τ i) ∧ (∀ z ∈ s, 0 < z) ∧
    ∀ z, z ∈ s ↔ ∃ b : Fin (2^n), Prefix τ i.val a.val b.val ∧ value b.val ((τ i).val+1) = z := by
  intro s
  refine ⟨?_,?_,fun z => ⟨fun h => ?_,?_⟩⟩
  · unfold s jump
    rw [fiber_size,depth_succ,show ∀ u v : ℕ,max u v-u=v-u by omega]
  · intro z hz
    obtain ⟨c,_,rfl⟩ := mem_image.mp hz
    exact grid_pos _ _
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    have d := digit_lt a.val (mem_range.mp hc)
    rw [←depth_succ] at d
    exact ⟨⟨_,d.trans_le (Nat.pow_le_pow_right (by decide) (depth_le τ _))⟩,
      (prefix_iff _ _ _ _).mpr (digit_prefix _ _ _).symm,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact fiber_mem ((prefix_iff _ _ _ _).mp hb)
end Path119
#print axioms Path119.prefix_iff
#print axioms Path119.P1
