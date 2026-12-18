import Check119.PathMax
namespace Path119
open Finset
variable {n : ℕ} (τ : Equiv.Perm (Fin n))

theorem jump_le_one_iff : (∀ i, jump τ i ≤ 1) ↔ τ = 1 := by
  constructor
  · intro j
    have all : ∀ i, jump τ i = 1 := by
      have le : ∀ i ∈ univ, jump τ i ≤ 1 := fun i _ => j i
      have eq : (∑ i, jump τ i) = ∑ _i : Fin n, 1 := by simp [sum_jump]
      exact fun i => (sum_eq_sum_iff_of_le le).mp eq i (mem_univ i)
    have d (k : ℕ) (hk : k ≤ n) : depth τ k = k := by
      induction k with
      | zero => simp
      | succ k ih =>
        let i : Fin n := ⟨k,hk⟩
        exact (depth_add_jump τ i).symm.trans (congrArg₂ Nat.add (ih (by omega)) (all i))
    ext i
    have a := depth_succ τ i
    rw [d _ i.isLt,d _ i.isLt.le] at a
    change (τ i).val = i.val
    omega
  rintro rfl i
  have h : i.val ≤ depth (1 : Equiv.Perm (Fin n)) i.val := by
    by_cases p : i.val = 0
    · omega
    let k : Fin n := ⟨i.val-1,by omega⟩
    have a := le_depth (1 : Equiv.Perm (Fin n)) k (k := i.val) (by unfold k; simp;omega)
    change i.val-1+1 ≤ _ at a
    omega
  rw [jump,depth_succ]
  simp only [Equiv.Perm.one_apply]
  omega

theorem pow_min_iff (a : ℕ) : a + 1 = 2 ^ a ↔ a ≤ 1 := by
  match a with
  | 0 | 1 => decide
  | k+2 =>
    have h := Nat.lt_two_pow_self (n:=k+1)
    rw [pow_succ]
    omega

theorem L_lower : 2*n ≤ L τ := by
  have h : (∑ i, (jump τ i + 1)) ≤ L τ := sum_le_sum fun _ _ => Nat.lt_two_pow_self
  rw [sum_add_distrib,sum_jump] at h
  simpa [two_mul] using h

theorem L_min : L τ = 2*n ↔ τ = 1 := by
  have le : ∀ i ∈ univ, jump τ i + 1 ≤ 2 ^ jump τ i := fun _ _ => Nat.lt_two_pow_self
  have h := sum_eq_sum_iff_of_le le
  rw [sum_add_distrib,sum_jump] at h
  rw [← jump_le_one_iff τ,eq_comm]
  simpa [L,two_mul,pow_min_iff] using h

theorem pow_step (a b : ℕ) : 2^a + 2^b ≤ 1 + 2^(a+b) ∧
    (2^a + 2^b = 1 + 2^(a+b) ↔ a = 0 ∨ b = 0) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb,add_comm]
  have h := Nat.lt_two_pow_self (n:=a)
  have k := Nat.lt_two_pow_self (n:=b)
  have g : 2^a + 2^b < 1 + 2^(a+b) := by
    rw [pow_add]
    nlinarith [show 2 ≤ 2^a by omega,show 2 ≤ 2^b by omega]
  exact ⟨g.le,iff_of_false g.ne (by simp [ha,hb])⟩

theorem L_step (i : Fin n) :
    2 ^ depth τ i.val + 2 ^ jump τ i ≤ 1 + 2 ^ depth τ (i.val+1) ∧
    (2 ^ depth τ i.val + 2 ^ jump τ i = 1 + 2 ^ depth τ (i.val+1) ↔
      depth τ i.val = 0 ∨ jump τ i = 0) := by
  rw [← depth_add_jump τ i]
  exact pow_step _ _

theorem L_upper : L τ ≤ 2^n + n - 1 := by
  have h := sum_le_sum (s:=univ) (fun i _ => (L_step τ i).1)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  have e := depth_sum τ (fun i => 2^i)
  rw [pow_zero] at e
  unfold L
  omega

variable [NeZero n]

theorem L_max : L τ = 2^n + n - 1 ↔ (τ 0).val+1 = n := by
  have h := sum_eq_sum_iff_of_le (s:=univ) (fun i _ => (L_step τ i).1)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  have e := depth_sum τ (fun i => 2^i)
  rw [pow_zero] at e
  unfold L
  have eq : 0 < 2 ^ n := Nat.pow_pos (by decide)
  refine Iff.trans (show _ ↔ (∑ i : Fin n, 2 ^ depth τ i.val) + ∑ i, 2 ^ jump τ i =
    n + ∑ i : Fin n, 2 ^ depth τ (i.val+1) from by omega) (h.trans ?_)
  rw [←jump_first]
  constructor
  · intro a
    apply Eq.trans _ (sum_jump τ)
    symm
    apply sum_eq_single_of_mem _ (mem_univ _)
    intro i _ hi
    have pos := depth_pos τ (k:=i.val) (by exact Nat.pos_of_ne_zero (fun z => hi (Fin.ext z)))
    exact ((L_step τ i).2.mp (a i (mem_univ i))).resolve_left pos.ne'
  intro a i _
  apply (L_step τ i).2.mpr
  by_cases hi : i.val = 0
  · left;rw [hi,depth_zero]
  right
  have b := depth_mono τ (show (0:Fin n).val+1 ≤ i.val from Nat.pos_of_ne_zero hi)
  rw [←depth_add_jump τ 0, a] at b
  rw [jump]
  have := depth_le τ (i.val+1)
  omega

theorem height_min : height τ = 1 ↔ τ = 1 := by
  have := height_pos τ
  rw [← jump_le_one_iff]
  exact (show height τ = 1 ↔ height τ ≤ 1 from by omega).trans
    (by simp [height,Finset.sup_le_iff])

theorem height_max : height τ = n ↔ (τ 0).val+1 = n := by
  rw [←jump_first]
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := exists_mem_eq_sup univ univ_nonempty (jump τ)
    have b := depth_le τ (i.val+1)
    rw [←depth_add_jump] at b
    have c : jump τ i = n := e.symm.trans h
    have z : i = 0 := by
      apply Fin.ext
      change i.val = 0
      by_contra a
      have := depth_pos τ (Nat.pos_of_ne_zero a)
      omega
    rwa [z] at c
  intro h
  exact (height_le τ).antisymm (h.ge.trans (jump_le_height τ 0))

theorem C_lower : 2 ≤ C τ := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ height τ from height_pos τ)
omit [NeZero n] in
theorem C_upper : C τ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (height_le τ)
theorem C_min : C τ = 2 ↔ τ = 1 := by
  rw [← height_min]
  exact (Nat.pow_right_injective (a:=2) le_rfl).eq_iff (a:=height τ) (b:=1)

theorem C_max : C τ = 2^n ↔ (τ 0).val+1 = n := by
  rw [← height_max]
  exact (Nat.pow_right_injective (a:=2) le_rfl).eq_iff

end Path119
#print axioms Path119.jump_le_one_iff
#print axioms Path119.pow_min_iff
#print axioms Path119.L_lower
#print axioms Path119.L_min
#print axioms Path119.pow_step
#print axioms Path119.L_step
#print axioms Path119.L_upper
#print axioms Path119.L_max
#print axioms Path119.height_min
#print axioms Path119.height_max
#print axioms Path119.C_lower
#print axioms Path119.C_upper
#print axioms Path119.C_min
#print axioms Path119.C_max
