import Check119.FnOpt
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Range
namespace FnOpt119
open Finset
open scoped Classical
variable {V A : Type} [Fintype V] (R : V → V → Prop)

noncomputable def cone (v : V) := univ.filter (R v)

abbrev Pieces := Set.range (cone R)
noncomputable def piece (v : V) : Pieces R := ⟨cone R v,v,rfl⟩

theorem piece_onto : Function.Surjective (piece R) := by
  rintro ⟨_,v,rfl⟩
  exact ⟨v,rfl⟩

theorem piece_le (refl : ∀ v, R v v) (trans : ∀ x y z, R x y → R y z → R x z)
    (v u : V) : R v u ↔ piece R u ≤ piece R v := by
  change R v u ↔ cone R u ⊆ cone R v
  constructor
  · intro h x hx
    exact mem_filter.mpr ⟨mem_univ _,trans v u x h (mem_filter.mp hx).2⟩
  intro sub
  exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ u,refl u⟩))).2

theorem same_piece (refl : ∀ v, R v v) (trans : ∀ x y z, R x y → R y z → R x z)
    (v u : V) : piece R v = piece R u ↔ R v u ∧ R u v := by
  rw [piece_le R refl trans,piece_le R refl trans,eq_comm]
  exact le_antisymm_iff

variable [Fintype A] [PartialOrder A] {n : ℕ} (β : V → A) (σ : Fin n ≃ V) (q : V → ℕ)
noncomputable def weight (a : A) : ℕ := ∏ v ∈ univ.filter (fun v => β v = a), q v

noncomputable def fresh (i : Fin n) : Finset V :=
  (cone R (σ i)).filter fun u => ∀ j, j < i → ¬ R (σ j) u

omit [Fintype A] [PartialOrder A] in
theorem weight_lower (onto : Function.Surjective β) (hq : ∀ v, 2 ≤ q v)
    (a : A) : 2 ≤ weight β q a := by
  obtain ⟨v,hv⟩ := onto a
  exact (hq v).trans (atom_le q hq (mem_filter.mpr ⟨mem_univ _,hv⟩))

theorem fresh_cost (rel : ∀ v u, R v u ↔ β u ≤ β v) (i : Fin n) :
    ∏ u ∈ fresh R σ i, q u = cost β σ (weight β q) i := by
  have e : fresh R σ i = univ.filter (fun v => β v ∈ block β σ i) := by
    ext v
    simp [fresh,cone,mem_block,rel]
  rw [e]
  exact (prod_fiberwise_eq_prod_filter _ _ β q).symm

theorem cone_high (onto : Function.Surjective β) (rel : ∀ v u, R v u ↔ β u ≤ β v) :
    univ.sup (fun v => ∏ u ∈ cone R v, q u) = high (weight β q) := by
  have eq (v) : ∏ u ∈ cone R v, q u = ∏ a ∈ down (β v), weight β q a := by
    have e : cone R v = univ.filter (fun u => β u ∈ down (β v)) := by
      ext u
      simp [cone,rel]
    rw [e]
    exact (prod_fiberwise_eq_prod_filter _ _ β q).symm
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [eq]
    exact le_sup (f:=fun b => ∏ a ∈ down b, weight β q a) (mem_univ _)
  apply Finset.sup_le
  intro a _
  obtain ⟨v,rfl⟩ := onto a
  rw [←eq]
  exact le_sup (f:=fun v => ∏ u ∈ cone R v, q u) (mem_univ _)

noncomputable def rawL := ∑ i, ∏ u ∈ fresh R σ i, q u
noncomputable def rawC := univ.sup fun i => ∏ u ∈ fresh R σ i, q u

theorem F3 [NeZero n] (refl : ∀ v, R v v) (trans : ∀ x y z, R x y → R y z → R x z)
    (hq : ∀ v, 2 ≤ q v) :
    let w := weight (piece R) q
    let top := univ.sup (fun v => ∏ u ∈ cone R v, q u)
    low n w ≤ rawL R σ q ∧ univ.sup w ≤ rawC R σ q ∧ rawC R σ q ≤ top ∧
    (rawL R σ q = low n w ↔ ∀ i, (block (piece R) σ i).card ≤ 1) ∧
    (∃ τ : Fin n ≃ V, rawL R τ q = low n w ∧ rawC R τ q = univ.sup w) ∧
    ∃ τ : Fin n ≃ V, rawC R τ q = top := by
  dsimp only
  have onto := piece_onto R
  have rel := piece_le R refl trans
  have hw := weight_lower _ q onto hq
  have l := L_bound _ σ _ onto hw
  have c := C_bound _ σ _ onto hw
  unfold rawL rawC
  simp_rw [fun τ => fresh_cost R _ τ q rel,cone_high R _ q onto rel]
  exact ⟨l.1,c.1,c.2,l.2,exists_min _ σ _ onto hw,exists_max _ σ _ onto hw⟩
end FnOpt119
#print axioms FnOpt119.piece_onto
#print axioms FnOpt119.piece_le
#print axioms FnOpt119.same_piece
#print axioms FnOpt119.weight_lower
#print axioms FnOpt119.fresh_cost
#print axioms FnOpt119.cone_high
#print axioms FnOpt119.F3
