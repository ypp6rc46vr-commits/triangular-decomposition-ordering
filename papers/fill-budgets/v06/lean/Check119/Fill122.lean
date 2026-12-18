import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Fill122
open Finset

-- τ is the deletion rank along a shortest path, oriented from 0 to d.
def gap (τ : ℕ → ℕ) (d k : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1<k ∧ k<e.2 ∧ e.2≤d ∧ τ k<τ e.1 ∧ τ k<τ e.2 ∧
    ∀ j,e.1<j → j<e.2 → τ j≤τ k

theorem path (τ : ℕ → ℕ) (d k : ℕ) (a : 0<k) (b : k<d)
    (l : τ k<τ 0) (r : τ k<τ d) : ∃ e,gap τ d k e := by
  let S := (range k).filter (fun i => τ k<τ i)
  let T := (Ioc k d).filter (fun i => τ k<τ i)
  have h : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr a,l⟩⟩
  have w : T.Nonempty := ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨b,le_rfl⟩,r⟩⟩
  obtain ⟨m,u⟩ := mem_filter.mp (max'_mem S h)
  obtain ⟨n,v⟩ := mem_filter.mp (min'_mem T w)
  refine ⟨(S.max' h,T.min' w),mem_range.mp m,(mem_Ioc.mp n).1,(mem_Ioc.mp n).2,u,v,?_⟩
  intro j hj kj
  by_contra! bad
  change S.max' h<j at hj
  change j<T.min' w at kj
  rcases lt_trichotomy j k with jk|jk|jk
  · exact hj.not_ge (le_max' S j (mem_filter.mpr ⟨mem_range.mpr jk,bad⟩))
  · subst j;omega
  exact kj.not_ge (min'_le T j (mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨jk,kj.le.trans (mem_Ioc.mp n).2⟩,bad⟩))

theorem fill (τ : ℕ → ℕ) (d : ℕ) (b : Finset (ℕ × ℕ))
    (inj : Set.InjOn τ (Set.Icc 0 d))
    (late : ∀ i,0<i → i<d → τ i<τ 0 ∧ τ i<τ d)
    (pay : ∀ k e,gap τ d k e → e∈b) : d-1≤b.card := by
  let R := Ioo 0 d
  have get (i : ↥R) : ∃ e,gap τ d i e := by
    obtain ⟨a,c⟩ := mem_Ioo.mp i.property
    exact path τ d i a c (late i a c).1 (late i a c).2
  choose f hf using get
  have g : Function.Injective f := by
    intro i j eq
    obtain ⟨a,c,u,_,_,h⟩ := hf i
    have hj := hf j
    rw [← eq] at hj
    obtain ⟨m,n,_,_,_,v⟩ := hj
    exact Subtype.ext (inj ⟨Nat.zero_le _,c.le.trans u⟩ ⟨Nat.zero_le _,n.le.trans u⟩
      (le_antisymm (v i a c) (h j m n)))
  have t : univ.image f ⊆ b := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact pay i _ (hf i)
  have z := card_le_card t
  rw [card_image_of_injective _ g,card_univ,Fintype.card_coe] at z
  simpa [R,Nat.card_Ioo] using z

theorem threshold (L b j : ℕ) (h : 1≤j) (pay : L-j≤b) :
    2^max 1 (L-b)≤(2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)

theorem reach (L b : ℕ) (h : 1≤L) :
    let k := max 1 (L-b)
    1≤k ∧ k≤L ∧ L-k≤b ∧ (k=1 ↔ L-1≤b) := by dsimp;omega

theorem terms (k : ℕ) : (∑ j∈range k,(1+2^(j+1)))+2=k+2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ,pow_succ 2 (k+1)]
    omega

theorem missed (a : ℕ) (h : 1≤a) :
    a+1<a+2 ∧ a+2<2*a+2 ∧ (2≤a → a+2<2*a+1) := by omega

-- E includes original and finally inserted edges, restricted to the induced path.
theorem close (τ : ℕ → ℕ) (d : ℕ) (E : ℕ → ℕ → Prop)
    (inj : Set.InjOn τ (Set.Icc 0 d))
    (edges : ∀ i,i<d → E i (i+1))
    (elim : ∀ i k j,i<k → k<j → j≤d → E i k → E k j → τ k<τ i → τ k<τ j → E i j)
    (n i j : ℕ) (lt : i<j) (hi : j≤d) (a : n≤τ i) (b : n≤τ j)
    (early : ∀ k,i<k → k<j → τ k<n) : E i j := by
  induction n generalizing i j with
  | zero =>
    have e : j=i+1 := by by_contra bad;have := early (i+1) (by omega) (by omega);omega
    rw [e];exact edges i (by omega)
  | succ n ih =>
    by_cases h : ∃ k,i<k ∧ k<j ∧ τ k=n
    · obtain ⟨k,u,v,w⟩ := h
      have l (r) (ri : i<r) (rj : r<j) (ne : r≠k) : τ r<n := by
        have p : τ r≠τ k := fun e => ne (inj ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ e)
        have := early r ri rj
        omega
      exact elim i k j u v hi
        (ih i k u (by omega) (by omega) w.ge (fun r ri rk => l r ri (by omega) (by omega)))
        (ih k j v hi w.ge (by omega) (fun r rk rj => l r (by omega) rj (by omega)))
        (by omega) (by omega)
    exact ih i j lt hi (by omega) (by omega) (by
      intro k u v
      have ne : τ k≠n := fun e => h ⟨k,u,v,e⟩
      have := early k u v
      omega)

theorem forced (τ : ℕ → ℕ) (d : ℕ) (E : ℕ → ℕ → Prop) (B : Finset (ℕ × ℕ))
    (inj : Set.InjOn τ (Set.Icc 0 d))
    (edges : ∀ i,i<d → E i (i+1))
    (elim : ∀ i k j,i<k → k<j → j≤d → E i k → E k j → τ k<τ i → τ k<τ j → E i j)
    (paid : ∀ i j,i+1<j → j≤d → E i j → (i,j)∈B)
    (late : ∀ i,0<i → i<d → τ i<τ 0 ∧ τ i<τ d) : d-1≤B.card := by
  apply fill τ d B inj late
  rintro k ⟨i,j⟩ ⟨l,r,h,a,b,w⟩
  exact paid i j (Nat.lt_of_le_of_lt l r) h
    (close τ d E inj edges elim (τ k+1) i j (l.trans r) h a b
      (fun x u v => Nat.lt_succ_of_le (w x u v)))
end Fill122
