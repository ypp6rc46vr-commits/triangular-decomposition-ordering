import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace FnOpt119
open Finset
open scoped Classical
variable {A V : Type} [Fintype A] [PartialOrder A] {n : ℕ}
  (β : V → A) (σ : Fin n ≃ V) (w : A → ℕ)

noncomputable def down (b : A) : Finset A := univ.filter fun a => a ≤ b
noncomputable def block (i : Fin n) : Finset A :=
  (down (β (σ i))).filter fun a => ∀ j, j < i → ¬ a ≤ β (σ j)
noncomputable def cost (i : Fin n) : ℕ := ∏ a ∈ block β σ i, w a
noncomputable def L : ℕ := ∑ i, cost β σ w i
noncomputable def C : ℕ := univ.sup (cost β σ w)
noncomputable def low (n : ℕ) (w : A → ℕ) : ℕ := n - Fintype.card A + ∑ a, w a
noncomputable def high (w : A → ℕ) : ℕ :=
  univ.sup (fun b => ∏ a ∈ down b, w a)

@[simp] theorem mem_down {a b : A} : a ∈ down b ↔ a ≤ b := by simp [down]

theorem mem_block {a : A} {i : Fin n} : a ∈ block β σ i ↔
    a ≤ β (σ i) ∧ ∀ j, j < i → ¬ a ≤ β (σ j) := by simp [block]

theorem block_first [NeZero n] : block β σ 0 = down (β (σ 0)) := by
  ext a
  simp [mem_block]

theorem exists_entry (onto : Function.Surjective β) (a : A) : ∃ i, a ∈ block β σ i := by
  let s := univ.filter fun i => a ≤ β (σ i)
  obtain ⟨v,hv⟩ := onto a
  have h : s.Nonempty := ⟨σ.symm v,by simp [s,hv]⟩
  refine ⟨s.min' h,(mem_block β σ).mpr ⟨(mem_filter.mp (min'_mem s h)).2,?_⟩⟩
  intro j hj le
  exact hj.not_ge (min'_le s j (mem_filter.mpr ⟨mem_univ _,le⟩))

theorem unique_entry {a : A} {i j : Fin n} (hi : a ∈ block β σ i)
    (hj : a ∈ block β σ j) : i = j := by
  rw [mem_block] at hi hj
  exact le_antisymm (le_of_not_gt fun h => hi.2 j h hj.1) (le_of_not_gt fun h => hj.2 i h hi.1)

theorem block_top {a : A} {i : Fin n} (ha : a ∈ block β σ i) :
    β (σ i) ∈ block β σ i := by
  rw [mem_block] at ha ⊢
  exact ⟨le_rfl,fun j hj h => ha.2 j hj (ha.1.trans h)⟩

theorem sum_block (onto : Function.Surjective β) (g : A → ℕ) :
    (∑ i, ∑ a ∈ block β σ i, g a) = ∑ a, g a := by
  choose e he using exists_entry β σ onto
  have s (i) : block β σ i = univ.filter (fun a => e a = i) := by
    ext a
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => unique_entry β σ (he a) h,fun h => h ▸ he a⟩
  simp_rw [s]
  exact sum_fiberwise _ _ _


def Prior : Prop := ∀ i a, a < β (σ i) → ∃ j, j < i ∧ β (σ j) = a

theorem prior_iff (onto : Function.Surjective β) :
    Prior β σ ↔ ∀ i, (block β σ i).card ≤ 1 := by
  constructor
  · intro h i
    have e (a : A) (ha : a ∈ block β σ i) : a = β (σ i) := by
      rw [mem_block] at ha
      by_contra ne
      obtain ⟨j,hj,f⟩ := h i a (lt_of_le_of_ne ha.1 ne)
      exact ha.2 j hj f.ge
    exact card_le_one.mpr fun a ha b hb => (e a ha).trans (e b hb).symm
  intro h i a ha
  obtain ⟨j,hj⟩ := exists_entry β σ onto a
  have e := card_le_one.mp (h j) _ (block_top β σ hj) _ hj
  refine ⟨j,?_,e⟩
  rcases lt_trichotomy j i with l|l|l
  · exact l
  · exact (ha.ne (l ▸ e.symm)).elim
  exact ((mem_block β σ).mp hj |>.2 i l ha.le).elim

theorem down_card_mono : StrictMono (fun a : A => (down a).card) := by
  intro a b h
  refine card_lt_card ⟨fun x hx => mem_down.mpr ((mem_down.mp hx).trans h.le),?_⟩
  intro rev
  exact h.not_ge (mem_down.mp (rev (mem_down.mpr le_rfl)))

include σ in
theorem prior_exists (onto : Function.Surjective β) :
    ∃ τ : Fin n ≃ V, Prior β τ := by
  let f := fun i => (down (β (σ i))).card
  let τ := (Tuple.sort f).trans σ
  refine ⟨τ,?_⟩
  intro i a ha
  obtain ⟨x,hx⟩ := onto a
  refine ⟨τ.symm x,?_,by rw [τ.apply_symm_apply,hx]⟩
  by_contra! h
  have e : (down (β (τ i))).card ≤ (down (β (τ (τ.symm x)))).card :=
    Tuple.monotone_sort f h
  rw [τ.apply_symm_apply,hx] at e
  exact (down_card_mono ha).not_ge e

section Weights
variable {X : Type} (q : X → ℕ) (hq : ∀ a, 2 ≤ q a)
include hq

theorem prod_mono {s t : Finset X} (h : s ⊆ t) :
    ∏ a ∈ s, q a ≤ ∏ a ∈ t, q a := by
  rw [←prod_sdiff (f:=q) h]
  exact Nat.le_mul_of_pos_left _ (prod_pos fun a _ => lt_of_lt_of_le (by decide) (hq a))

theorem atom_le {s : Finset X} {a : X} (ha : a ∈ s) :
    q a ≤ ∏ b ∈ s, q b := by
  simpa using prod_mono q hq (singleton_subset_iff.mpr ha)

theorem prod_merge (s : Finset X) :
    1 + ∑ a ∈ s, q a ≤ s.card + ∏ a ∈ s, q a ∧
    (1 + ∑ a ∈ s, q a = s.card + ∏ a ∈ s, q a ↔ s.card ≤ 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,prod_insert ha]
    rcases s.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simp
    have k : 2 ≤ ∏ b ∈ s, q b := (hq b).trans (atom_le q hq hb)
    have bnd : q a + ∏ b ∈ s, q b ≤ q a * ∏ b ∈ s, q b := by
      nlinarith [hq a]
    have pos := card_pos.mpr (show s.Nonempty from ⟨b,hb⟩)
    omega
end Weights

theorem L_bound (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a) :
    low n w ≤ L β σ w ∧ (L β σ w = low n w ↔ ∀ i, (block β σ i).card ≤ 1) := by
  have m : Fintype.card A ≤ n := by
    simpa using Fintype.card_le_of_surjective (β ∘ σ) (onto.comp σ.surjective)
  have total : (∑ i, (block β σ i).card) = Fintype.card A := by
    simpa using sum_block β σ onto (fun _ => 1)
  have z (i) (_ : i ∈ univ) := (prod_merge w hw (block β σ i)).1
  have le := sum_le_sum z
  have iff := sum_eq_sum_iff_of_le z
  simp only [sum_add_distrib,sum_block β σ onto,total,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one,mem_univ,forall_true_left] at le iff
  unfold L low cost
  refine ⟨by omega,?_⟩
  have e : (∀ i, (block β σ i).card ≤ 1) ↔
      ∀ i, 1 + ∑ a ∈ block β σ i, w a = (block β σ i).card + ∏ a ∈ block β σ i, w a :=
    forall_congr' fun i => (prod_merge w hw (block β σ i)).2.symm
  rw [e,←iff]
  omega


theorem L_min_iff (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a) :
    L β σ w = low n w ↔ Prior β σ :=
  (L_bound β σ w onto hw).2.trans (prior_iff β σ onto).symm

theorem C_bound (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a) :
    univ.sup w ≤ C β σ w ∧ C β σ w ≤ high w := by
  constructor
  · apply Finset.sup_le
    intro a _
    obtain ⟨i,hi⟩ := exists_entry β σ onto a
    exact (atom_le w hw hi).trans (le_sup (f:=cost β σ w) (mem_univ i))
  apply Finset.sup_le
  intro i _
  exact (prod_mono w hw (filter_subset _ (down (β (σ i))))).trans
    (le_sup (f:=fun b => ∏ a ∈ down b, w a) (mem_univ (β (σ i))))

theorem C_min_iff (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a) :
    C β σ w = univ.sup w ↔ ∀ i, cost β σ w i ≤ univ.sup w := by
  have lo := (C_bound β σ w onto hw).1
  rw [le_antisymm_iff,and_iff_left lo]
  simp [C,Finset.sup_le_iff]

theorem min_both (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a)
    (h : L β σ w = low n w) : C β σ w = univ.sup w := by
  apply (C_min_iff β σ w onto hw).mpr
  intro i
  have le : block β σ i ⊆ {β (σ i)} := by
    intro a ha
    exact mem_singleton.mpr (card_le_one.mp ((L_bound β σ w onto hw).2.mp h i)
      _ ha _ (block_top β σ ha))
  have d := prod_mono w hw le
  rw [prod_singleton] at d
  exact d.trans (le_sup (f:=w) (mem_univ _))

include σ in
theorem exists_min (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a) :
    ∃ τ : Fin n ≃ V, L β τ w = low n w ∧ C β τ w = univ.sup w := by
  obtain ⟨τ,p⟩ := prior_exists β σ onto
  have h := (L_min_iff β τ w onto hw).mpr p
  exact ⟨τ,h,min_both β τ w onto hw h⟩

theorem prod_strict {X : Type} (q : X → ℕ) (hq : ∀ a, 2 ≤ q a) {s t : Finset X}
    (h : s ⊂ t) : ∏ a ∈ s, q a < ∏ a ∈ t, q a := by
  obtain ⟨b,hb,hn⟩ := exists_of_ssubset h
  apply lt_of_lt_of_le _ (prod_mono q hq (insert_subset hb h.1))
  rw [prod_insert hn]
  have pos : 0 < ∏ a ∈ s, q a := prod_pos fun a _ => lt_of_lt_of_le (by decide) (hq a)
  nlinarith [hq b]

variable [NeZero n]
theorem C_max_iff (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a) :
    C β σ w = high w ↔ ∃ i, block β σ i = down (β (σ i)) ∧
      ∏ a ∈ down (β (σ i)), w a = high w := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := exists_mem_eq_sup univ univ_nonempty (cost β σ w)
    have eq : ∏ a ∈ block β σ i, w a = high w := e.symm.trans h
    have same : block β σ i = down (β (σ i)) := by
      have sub : block β σ i ⊆ down (β (σ i)) := filter_subset _ _
      apply Subset.antisymm sub
      by_contra ne
      have lt := prod_strict w hw (show block β σ i ⊂ down (β (σ i)) from ⟨sub,ne⟩)
      have le : ∏ a ∈ down (β (σ i)), w a ≤ high w :=
        le_sup (f:=fun b => ∏ a ∈ down b, w a) (mem_univ _)
      exact (lt.trans_le le).ne eq
    rw [same] at eq
    exact ⟨i,same,eq⟩
  rintro ⟨i,hs,e⟩
  apply (C_bound β σ w onto hw).2.antisymm
  rw [←e,←hs]
  exact le_sup (f:=cost β σ w) (mem_univ i)

include σ in
theorem exists_max (onto : Function.Surjective β) (hw : ∀ a, 2 ≤ w a) :
    ∃ τ : Fin n ≃ V, C β τ w = high w := by
  obtain ⟨a,_,e⟩ := exists_mem_eq_sup (univ : Finset A)
    ⟨β (σ 0),mem_univ _⟩ (fun b => ∏ b' ∈ down b, w b')
  obtain ⟨v,hv⟩ := onto a
  let τ := (Equiv.swap 0 (σ.symm v)).trans σ
  refine ⟨τ,(C_max_iff β τ w onto hw).mpr ⟨0,block_first _ _,?_⟩⟩
  have z : β (τ 0) = a := by simp [τ,hv]
  rw [z]
  exact e.symm

end FnOpt119
#print axioms FnOpt119.mem_down
#print axioms FnOpt119.mem_block
#print axioms FnOpt119.block_first
#print axioms FnOpt119.exists_entry
#print axioms FnOpt119.unique_entry
#print axioms FnOpt119.block_top
#print axioms FnOpt119.sum_block
#print axioms FnOpt119.prior_iff
#print axioms FnOpt119.down_card_mono
#print axioms FnOpt119.prior_exists
#print axioms FnOpt119.prod_mono
#print axioms FnOpt119.atom_le
#print axioms FnOpt119.prod_merge
#print axioms FnOpt119.L_bound
#print axioms FnOpt119.L_min_iff
#print axioms FnOpt119.C_bound
#print axioms FnOpt119.C_min_iff
#print axioms FnOpt119.min_both
#print axioms FnOpt119.exists_min
#print axioms FnOpt119.prod_strict
#print axioms FnOpt119.C_max_iff
#print axioms FnOpt119.exists_max
