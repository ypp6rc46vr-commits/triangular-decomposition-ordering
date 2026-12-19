import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Switch121
noncomputable section

def gates (p n x y : ℂ) : Prop :=
  (x+y)*(x+y-2)+2*(x-y)*(x+y-3)-4*(x-y)*p=0 ∧
  (x+y)*(x+y-2)-2*(x-y)*(x+y-3)+4*(x-y)*n=0

def outputs (p n : ℂ) := (p=0 ∧ n=0) ∨ (p=1 ∧ n=0) ∨ (p=0 ∧ n=1)

def fiber (p n x y : ℂ) := (x=0 ∧ y=0) ∨ (x=1 ∧ y=1) ∨
   (x=4 ∧ y=0 ∧ p=1 ∧ n=0) ∨ (x=0 ∧ y=4 ∧ p=0 ∧ n=1)

theorem solve (p n x y : ℂ) (legal : outputs p n) :
    gates p n x y ↔ fiber p n x y := by
  constructor
  · rintro ⟨a,b⟩
    have h : (x-y)*(x+y-3-p-n)=0 := by linear_combination a/4-b/4
    have g : (x+y)*(x+y-2)-2*(x-y)*(p-n)=0 := by linear_combination a/2+b/2
    rcases mul_eq_zero.mp h with h|h
    · rw [h] at g
      simp only [mul_zero,zero_mul,sub_zero] at g
      rcases mul_eq_zero.mp g with g|g
      · exact Or.inl ⟨by linear_combination (g+h)/2,by linear_combination (g-h)/2⟩
      · exact Or.inr (Or.inl ⟨by linear_combination (g+h)/2,by linear_combination (g-h)/2⟩)
    have e : x+y=3+p+n := by linear_combination h
    rw [e] at g
    rcases legal with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num at g
    · exact Or.inr (Or.inr (Or.inl ⟨by linear_combination e/2-g/4,by linear_combination e/2+g/4,rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linear_combination e/2+g/4,by linear_combination e/2-g/4,rfl,rfl⟩))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> unfold gates <;> norm_num

theorem simple (p n x y : ℂ) (legal : outputs p n) (h : gates p n x y) :
    -2*(x-y)*(p-n)-(x+y-3-p-n)*(2*(x+y)-2) ≠ 0 := by
  have f := (solve _ _ _ _ legal).mp h
  rcases legal with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩ <;> norm_num at *

inductive Reg (B : Type)
| p | q | x | y | aux (i : B)
open Reg
variable {B : Type}
abbrev Word (B : Type) := Reg B → ℂ

structure Circuit (B : Type) where
  P : (B → ℂ) → Prop
  pos : B
  neg : B
  exists_word : ∃ w, P w
  bools : ∀ w, P w → ∀ i, w i=0 ∨ w i=1
  pair : ∀ w, P w → outputs (w pos) (w neg)

def valid (C : Circuit B) (s : Word B) : Prop :=
  C.P (fun i => s (aux i)) ∧ gates (s (aux C.pos)) (s (aux C.neg)) (s x) (s y) ∧
  (s p=0 ∨ s p=1) ∧ (s q=s p ∨ s q=s p+1)

def event (C : Circuit B) (τ : Reg B → ℕ) :=
  ∃ (j : Reg B) (a b c : Word B), valid C a ∧ valid C b ∧ valid C c ∧
    (∀ i, τ i < τ j → a i=b i ∧ b i=c i) ∧
    a j ≠ b j ∧ b j ≠ c j ∧ a j ≠ c j

def pt (w : B → ℂ) (P Q X Y : ℂ) : Word B
| p => P
| q => Q
| x => X
| y => Y
| aux i => w i

theorem values {C : Circuit B} {a : Word B} (h : valid C a) :
    fiber (a (aux C.pos)) (a (aux C.neg)) (a x) (a y) :=
  (solve _ _ _ _ (C.pair _ h.1)).mp h.2.1
theorem pairOnly {a b c u v : ℂ} (ha : a=u ∨ a=v) (hb : b=u ∨ b=v)
    (hc : c=u ∨ c=v) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False := by
  rcases ha with h|h <;> rcases hb with i|i <;> rcases hc with j|j <;> grind

theorem xy {C : Circuit B} {a : Word B} (h : valid C a) :
    (a x=0 ∨ a x=1 ∨ a (aux C.pos)=1) ∧
    (a y=0 ∨ a y=1 ∨ a (aux C.neg)=1) ∧
    (a x=1 ↔ a y=1) ∧ (a x=1 ∨ a x=0 ∨ a x=4) ∧ (a y=1 ∨ a y=0 ∨ a y=4) := by
  rcases values h with ⟨e,f⟩|⟨e,f⟩|⟨e,f,g,k⟩|⟨e,f,g,k⟩ <;> norm_num [*]

def possible (C : Circuit B) (i : B) := ∃ w, C.P w ∧ w i=1

theorem response (C : Circuit B) (τ : Reg B → ℕ)
    (tp : τ p ≠ τ q) (tx : τ x ≠ τ y) :
    event C τ ↔ τ q < τ p ∨ (τ x < τ y ∧ possible C C.pos) ∨
      (τ y < τ x ∧ possible C C.neg) := by
  constructor
  · rintro ⟨j,a,b,c,A,B',D,pr,ab,bc,ac⟩
    by_cases hq : τ q < τ p
    · exact .inl hq
    right
    obtain ⟨x1,y1,e1,f1,g1⟩ := xy A
    obtain ⟨x2,y2,e2,f2,g2⟩ := xy B'
    obtain ⟨x3,y3,e3,f3,g3⟩ := xy D
    cases j with
    | p => exact (pairOnly A.2.2.1 B'.2.2.1 D.2.2.1 ab bc ac).elim
    | aux i => exact (pairOnly (C.bools _ A.1 i) (C.bools _ B'.1 i) (C.bools _ D.1 i) ab bc ac).elim
    | q =>
      obtain ⟨e,f⟩ := pr p (by omega)
      have aa := A.2.2.2
      have bb := B'.2.2.2
      rw [e,f] at aa
      rw [f] at bb
      exact (pairOnly aa bb D.2.2.2 ab bc ac).elim
    | x =>
      rcases tx.lt_or_gt with lt|lt
      · left
        refine ⟨lt,?_⟩
        by_contra neg
        have h (w : Word B) (hw : valid C w) : w x=0 ∨ w x=1 :=
          ((xy hw).1).elim Or.inl
            (fun h => h.elim Or.inr fun u => (neg ⟨_,hw.1,u⟩).elim)
        exact pairOnly (h a A) (h b B') (h c D) ab bc ac
      · obtain ⟨e,f⟩ := pr y lt
        by_cases h : c y=1
        · exact (ab ((e1.mpr (e.trans (f.trans h))).trans (e2.mpr (f.trans h)).symm)).elim
        · exact (pairOnly (f1.resolve_left (by grind)) (f2.resolve_left (by grind))
            (f3.resolve_left (by grind)) ab bc ac).elim
    | y =>
      rcases tx.lt_or_gt with lt|lt
      · obtain ⟨e,f⟩ := pr x lt
        by_cases h : c x=1
        · exact (ab ((e1.mp (e.trans (f.trans h))).trans (e2.mp (f.trans h)).symm)).elim
        · exact (pairOnly (g1.resolve_left (by grind)) (g2.resolve_left (by grind))
            (g3.resolve_left (by grind)) ab bc ac).elim
      · right
        refine ⟨lt,?_⟩
        by_contra neg
        have h (w : Word B) (hw : valid C w) : w y=0 ∨ w y=1 :=
          ((xy hw).2.1).elim Or.inl (fun h => h.elim Or.inr fun u => (neg ⟨_,hw.1,u⟩).elim)
        exact pairOnly (h a A) (h b B') (h c D) ab bc ac
  · rintro (h|⟨h,w,hw,ep⟩|⟨h,w,hw,en⟩)
    · obtain ⟨w,hw⟩ := C.exists_word
      refine ⟨q,pt w 0 0 0 0,pt w 0 1 0 0,pt w 1 2 0 0,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first | norm_num [valid,gates,pt,hw];done | intro i hi;cases i <;> simp [pt] at *; omega
    · have en : w C.neg=0 := by
        have t := C.pair w hw
        unfold outputs at t
        grind
      refine ⟨x,pt w 0 0 0 0,pt w 0 0 1 1,pt w 0 0 4 0,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first | norm_num [valid,gates,pt,hw,ep,en];done | intro i hi;cases i <;> simp [pt] at *; omega
    · have ep : w C.pos=0 := by
        have t := C.pair w hw
        unfold outputs at t
        grind
      refine ⟨y,pt w 0 0 0 0,pt w 0 0 1 1,pt w 0 0 0 4,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first | norm_num [valid,gates,pt,hw,ep,en];done | intro i hi;cases i <;> simp [pt] at *; omega

theorem threeValues (C : Circuit B) (i : Reg B) : ∃ u v w : ℂ,
    ∀ s, valid C s → s i = u ∨ s i = v ∨ s i = w := by
  cases i with
  | aux j => exact ⟨0,1,1,fun s h => by simpa using (C.bools _ h.1 j)⟩
  | p => exact ⟨0,1,1,fun s h => by simpa using h.2.2.1⟩
  | q =>
    refine ⟨0,1,2,fun s h => ?_⟩
    rcases h.2.2.1 with u|u <;> rcases h.2.2.2 with v|v <;> norm_num [v,u]
  | x => exact ⟨1,0,4,fun s h => (xy h).2.2.2.1⟩
  | y => exact ⟨1,0,4,fun s h => (xy h).2.2.2.2⟩

theorem twoValues (C : Circuit B) (τ : Reg B → ℕ) (tx : τ x ≠ τ y) :
    ∃ (j : Reg B) (a b : Word B), valid C a ∧ valid C b ∧
    (∀ i, τ i < τ j → a i=b i) ∧ a j ≠ b j := by
  obtain ⟨w,hw⟩ := C.exists_word
  rcases tx.lt_or_gt with h|h
  · refine ⟨x,pt w 0 0 0 0,pt w 0 0 1 1,?_,?_,?_,?_⟩
    all_goals first | norm_num [valid,gates,pt,hw];done | intro i hi;cases i <;> simp [pt] at *; omega
  · refine ⟨y,pt w 0 0 0 0,pt w 0 0 1 1,?_,?_,?_,?_⟩
    all_goals first | norm_num [valid,gates,pt,hw];done | intro i hi;cases i <;> simp [pt] at *; omega

theorem protectedIndex {ι : Type} (realP estimate : ι → ℝ) (lo j : ι) (v δ : ℝ)
    (h : v+2*δ < 2/3) (minim : ∀ i, estimate j ≤ estimate i)
    (low : realP lo ≤ v) (err : ∀ i, |estimate i-realP i| ≤ δ) :
    realP j < 2/3 := by
  linarith [(abs_le.mp (err j)).1,(abs_le.mp (err lo)).2,minim lo]
end
end Switch121
