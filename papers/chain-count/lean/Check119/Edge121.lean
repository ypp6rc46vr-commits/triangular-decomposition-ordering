import Check119.Eight121
import Mathlib.Data.NNReal.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose

open Eight121 NNReal
namespace Edge121
variable {α : Type}
abbrev W (α : Type) := List α → ℝ≥0

def Ach : List ℕ → Lang α → W α → ℝ≥0 → Prop
| [], S, w, u => S [] ∧ u = w []
| d::ds, S, w, u => ∃ (A : Finset α) (v : α → ℝ≥0), A.Nonempty ∧ A.card = d ∧
   (∀ x ∈ A, Ach ds (fun l => S (x::l)) (fun l => w (x::l)) (v x)) ∧ u = ∑ x ∈ A, v x

def weight (m : List Bool) (f g : W α) : W α :=
 fun w => f (takeSide true m w) * g (takeSide false m w)

theorem upper {m : List Bool} {d : List ℕ} {S T : Lang α} {f g : W α}
    {u : ℝ≥0} (len : m.length = d.length)
    (h : Ach d (weave m S T) (weight m f g) u) :
    ∃ a b, Ach (takeSide true m d) S f a ∧ Ach (takeSide false m d) T g b ∧ u ≤ a*b := by
  classical
  induction m generalizing d S T f g u with
  | nil =>
    cases d with
    | nil =>
      obtain ⟨⟨s,t⟩,rfl⟩ := h
      exact ⟨_,_,⟨s,rfl⟩,⟨t,rfl⟩,le_rfl⟩
    | cons => simp at len
  | cons e ss ih =>
    cases d with
    | nil => simp at len
    | cons x xs =>
      have len' : ss.length = xs.length := Nat.succ.inj len
      obtain ⟨A,v,ne,c,p,rfl⟩ := h
      cases e
      · have pump := fun (i : α) (hi : i ∈ A) =>
          ih (u:=v i) (S:=S) (T:=fun l => T (i::l)) (f:=f) (g:=fun l => g (i::l)) len' (p i hi)
        choose! a b ha hb hv using pump
        obtain ⟨j,hj,e⟩ := Finset.exists_max_image A a ne
        refine ⟨a j,∑ i ∈ A, b i,ha j hj,⟨A,b,ne,c,hb,rfl⟩,?_⟩
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i hi => (hv i hi).trans (mul_le_mul_right' (e i hi) _))
      · have pump := fun (i : α) (hi : i ∈ A) =>
          ih (u:=v i) (S:=fun l => S (i::l)) (T:=T) (f:=fun l => f (i::l)) (g:=g) len' (p i hi)
        choose! a b ha hb hv using pump
        obtain ⟨j,hj,e⟩ := Finset.exists_max_image A b ne
        refine ⟨∑ i ∈ A, a i,b j,⟨A,a,ne,c,ha,rfl⟩,hb j hj,?_⟩
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i hi => (hv i hi).trans (mul_le_mul_left' (e i hi) _))

theorem lower {m : List Bool} {d : List ℕ} {S T : Lang α} {f g : W α}
    {a b : ℝ≥0} (len : m.length = d.length) (h : Ach (takeSide true m d) S f a)
    (k : Ach (takeSide false m d) T g b) :
    Ach d (weave m S T) (weight m f g) (a*b) := by
  induction m generalizing d S T f g a b with
  | nil =>
    cases d with
    | nil =>
      obtain ⟨s,rfl⟩ := h
      obtain ⟨t,rfl⟩ := k
      exact ⟨⟨s,t⟩,rfl⟩
    | cons => simp at len
  | cons e ss ih =>
    cases d with
    | nil => simp at len
    | cons x xs =>
      have len' : ss.length = xs.length := Nat.succ.inj len
      cases e
      · obtain ⟨A,v,ne,c,p,rfl⟩ := k
        exact ⟨A,fun i => a*v i,ne,c,fun i hi => ih (T:=fun l => T (i::l)) (g:=fun l => g (i::l)) len' h (p i hi),Finset.mul_sum ..⟩
      · obtain ⟨A,v,ne,c,p,rfl⟩ := h
        exact ⟨A,fun i => v i*b,ne,c,fun i hi => ih (S:=fun l => S (i::l)) (f:=fun l => f (i::l)) len' (p i hi) k,Finset.sum_mul ..⟩

def Best (d : List ℕ) (S : Lang α) (f : W α) (a : ℝ≥0) :=
  Ach d S f a ∧ ∀ v, Ach d S f v → v ≤ a

theorem product {m : List Bool} {d : List ℕ} {S T : Lang α} {f g : W α}
    {a b : ℝ≥0} (len : m.length = d.length) (h : Best (takeSide true m d) S f a)
    (k : Best (takeSide false m d) T g b) :
    Best d (weave m S T) (weight m f g) (a*b) := by
  refine ⟨lower len h.1 k.1,?_⟩
  intro v hv
  obtain ⟨x,y,hx,hy,e⟩ := upper len hv
  exact e.trans ((mul_le_mul_right' (h.2 x hx) y).trans (mul_le_mul_left' (k.2 y hy) a))

theorem feasible {m : List Bool} {d : List ℕ} {S T : Lang α} {f g : W α}
    (len : m.length = d.length) :
    (∃ v, Ach d (weave m S T) (weight m f g) v) ↔
    (∃ a, Ach (takeSide true m d) S f a) ∧ (∃ b, Ach (takeSide false m d) T g b) := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,b,ha,hb,_⟩ := upper len hv
    exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a*b,lower len ha hb⟩
end Edge121
