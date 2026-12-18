import Check119.FnSat
import Check119.CySparse

namespace Fn119
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n : ℕ} {B : Type} [Fintype B]

def F2records (S : Finset (Fin n → ℂ)) (E D T : B → Fin n → ℕ) :=
  ∃ use : B → (Fin n → ℂ) → Prop,
    (∀ x ∈ S, ∃ b, use b x) ∧
    ∀ b i (y : Fin n → ℂ), ∃ p : ℂ[X], ∀ x ∈ S, use b x → (∀ j, j < i → x j = y j) →
      p ≠ 0 ∧ p.natDegree ≤ E b i ∧ p.natDegree ≤ D b i ∧ p.support.card ≤ T b i ∧ p.eval (x i) = 0

theorem countPositive (p : ℂ[X]) (nz : p ≠ 0) (Z : Finset ℂ)
    (pos : ∀ z ∈ Z, ∃ a : ℝ, 0 < a ∧ (a:ℂ) = z) (zero : ∀ z ∈ Z, p.eval z = 0) :
    Z.card < p.support.card ∧ Z.card ≤ p.natDegree := by
  have eq (z) (hz : z ∈ Z) : 0 < z.re ∧ (z.re:ℂ) = z := by
    obtain ⟨a,ha,rfl⟩ := pos z hz
    simpa using ha
  have e := Cycle119.sparse_complex p nz (Z.image Complex.re)
    (by intro x hx;obtain ⟨z,hz,rfl⟩ := mem_image.mp hx; exact (eq z hz).1)
    (by intro x hx;obtain ⟨z,hz,rfl⟩ := mem_image.mp hx;rw [(eq z hz).2,zero z hz])
  rw [card_image_of_injOn (by
    intro x hx y hy h
    exact (eq x hx).2.symm.trans ((congrArg Complex.ofReal h).trans (eq y hy).2))] at e
  refine ⟨e,?_⟩
  have b : p.support.card ≤ p.natDegree + 1 := by
    rw [← card_range (p.natDegree + 1)]
    exact card_le_card fun i hi => mem_range.mpr (Nat.lt_succ_of_le
      (le_natDegree_of_ne_zero (mem_support_iff.mp hi)))
  omega

theorem F2layer (S : Finset (Fin n → ℂ)) (f : Fin n → ℕ)
    (pos : ∀ x ∈ S, ∀ i, ∃ z : ℝ, 0 < z ∧ (z:ℂ) = x i)
    (fib : ∀ i, ∀ y ∈ S, ((S.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i)).card = f i)
    (E D T : B → Fin n → ℕ) (h : F2records S E D T) (i : Fin n) (y) (hy : y ∈ S) :
    f i ≤ ∑ b, E b i ∧ f i ≤ ∑ b, D b i ∧ f i ≤ ∑ b, (T b i - 1) ∧
    f i + 1 ≤ ∑ b, T b i := by
  obtain ⟨use,cover,q⟩ := h
  choose p hp using fun b => q b i y
  let U := S.filter (fun x => ∀ j, j < i → x j = y j)
  let Z := fun b => (U.filter (use b)).image (fun x => x i)
  have sub : U.image (fun x => x i) ⊆ univ.biUnion Z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb⟩ := cover x (mem_filter.mp hx).1
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hb⟩,rfl⟩⟩
  have le : f i ≤ ∑ b, (Z b).card :=
    (fib i y hy).symm.trans_le ((card_le_card sub).trans card_biUnion_le)
  have gap (b) : (Z b).card ≤ E b i ∧ (Z b).card ≤ D b i ∧
      (Z b).card ≤ T b i-1 ∧ ((Z b).Nonempty → (Z b).card < T b i) := by
    rcases (Z b).eq_empty_or_nonempty with a|⟨z,hz⟩
    · simp [a]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,used⟩ := mem_filter.mp hx
    obtain ⟨sx,pre⟩ := mem_filter.mp hx
    obtain ⟨nz,d,v,t,_⟩ := hp b x sx used pre
    obtain ⟨s,r⟩ := countPositive (p b) nz (Z b)
      (by
        intro z hz;obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact pos u (mem_filter.mp (mem_filter.mp hu).1).1 i)
      (by
        intro z hz;obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        obtain ⟨hu,a⟩ := mem_filter.mp hu
        exact (hp b u (mem_filter.mp hu).1 a (mem_filter.mp hu).2).2.2.2.2)
    exact ⟨r.trans d,r.trans v,by omega,fun _ => s.trans_le t⟩
  refine ⟨le.trans (sum_le_sum (fun b _ => (gap b).1)),
    le.trans (sum_le_sum (fun b _ => (gap b).2.1)),
    le.trans (sum_le_sum (fun b _ => (gap b).2.2.1)),?_⟩
  obtain ⟨b,hb⟩ := cover y hy
  have active : (Z b).Nonempty :=
    ⟨y i,mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,fun _ _ => rfl⟩,hb⟩,rfl⟩⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt le
    (sum_lt_sum (fun j _ => (gap j).2.2.1.trans (Nat.sub_le _ _))
      ⟨b,mem_univ _,(gap b).2.2.2 active⟩))

end
end Fn119
#print axioms Fn119.countPositive
#print axioms Fn119.F2layer

namespace Fn119
open Finset
open scoped Classical
variable {n : ℕ} {B : Type} [Fintype B]

def F2budget (f : Fin n → ℕ) (w : B → Fin n → ℕ) : Prop :=
  (∀ i, f i ≤ ∑ b, w b i) ∧
  (∑ i, f i) ≤ ∑ b, ∑ i, w b i ∧
  univ.sup f ≤ univ.sup (fun i => ∑ b, w b i) ∧
  univ.sup f ≤ ∑ b, univ.sup (w b)

theorem F2aggregate (f : Fin n → ℕ) (w : B → Fin n → ℕ) (h : ∀ i, f i ≤ ∑ b, w b i) :
    F2budget f w := by
  refine ⟨h,?_,?_,?_⟩
  · rw [sum_comm (f:=w)]
    exact sum_le_sum fun i _ => h i
  · exact Finset.sup_le fun i hi => (h i).trans (le_sup (f:=fun j => ∑ b, w b j) hi)
  exact Finset.sup_le fun i hi => (h i).trans (sum_le_sum fun b _ => le_sup hi)

theorem F2lower (S : Finset (Fin n → ℂ)) (ne : S.Nonempty) (f : Fin n → ℕ)
    (pos : ∀ x ∈ S, ∀ i, ∃ z : ℝ, 0 < z ∧ (z:ℂ) = x i)
    (fib : ∀ i, ∀ y ∈ S, ((S.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i)).card = f i)
    (E D T : B → Fin n → ℕ) (h : F2records S E D T) :
    F2budget f E ∧ F2budget f D ∧ F2budget f (fun b i => T b i - 1) ∧
    F2budget (fun i => f i + 1) T ∧
    n + ∑ i, f i ≤ ∑ b, ∑ i, T b i := by
  obtain ⟨y,hy⟩ := ne
  have a := fun i => F2layer S f pos fib E D T h i y hy
  have b := F2aggregate (fun i => f i+1) T (fun i => (a i).2.2.2)
  refine ⟨F2aggregate f E (fun i => (a i).1),F2aggregate f D (fun i => (a i).2.1),
    F2aggregate f _ (fun i => (a i).2.2.1),b,?_⟩
  simpa [sum_add_distrib,add_comm] using b.2.1
end Fn119
#print axioms Fn119.F2aggregate
#print axioms Fn119.F2lower
