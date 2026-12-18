import Check119.SignPairCover
import Check119.Order122Search
namespace CrossOrd122
open Finset Polynomial
open scoped Classical

def inc (b : Bool) : ℕ := if b then 2 else 1
def read (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | j+1 => (if j=0 then 1 else 2*read x j)+inc (x j)

theorem distinct (x y : ℕ → Bool) (n : ℕ) (e : read x n=read y n) :
    ∀ i<n,x i=y i := by
  induction n with
  | zero => simp
  | succ j ih =>
    have pair : read x j=read y j ∧ x j=y j := by
      rw [read,read] at e
      cases a : x j <;> cases b : y j <;> simp [inc,a,b] at e ⊢ <;>
        by_cases h : j=0 <;> simp [h,read] at * <;> omega
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact h ▸ pair.2
    exact ih pair.1 i h

def active (t : ℕ) : ℕ → ℕ
  | 0 => 1+t
  | j+1 => (if j=0 then active t j else 2*active t j)+1

theorem allRows (j : ℕ) : Function.Injective (fun t => active t j) := by
  induction j with
  | zero => intro a b e;simpa [active] using e
  | succ j ih =>
    intro a b e
    dsimp only at e
    rw [active,active] at e
    apply ih
    change active a j = active b j
    split_ifs at e <;> omega

def pad {L : ℕ} (b : Fin L → Bool) (i : ℕ) : Bool :=
  if h : i<L then b ⟨i,h⟩ else false

theorem fiber (L j : ℕ) :
    Function.Injective (fun b : Fin L → Bool => active (read (pad b) L) j) := by
  intro a b h
  have e := distinct _ _ _ (allRows j h)
  funext i
  simpa [pad] using e i i.isLt

theorem shared {I B : Type} [Fintype B] (L : ℕ) (sz : Fintype.card B=2^L) (E : Finset I) (P : I → ℂ[X])
    (A : I → Finset B) (v : B → ℝ)
    (inj : Function.Injective v) (cov : univ⊆E.biUnion A)
    (ok : ∀ i∈E,P i≠0 ∧ ∀ x∈A i,0<v x ∧ (P i).eval (v x:ℂ)=0) :
    2^L≤∑ i∈E,(P i).natDegree ∧ 2^L+1≤∑ i∈E,(P i).support.card := by
  have non : 1≤E.card := by
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card B by rw [sz];positivity)
    obtain ⟨i,h,_⟩ := mem_biUnion.mp (cov (mem_univ b))
    exact card_pos.mpr ⟨i,h⟩
  have h := SignPair.mixed E univ A (fun _ => v) P 1 cov ok (by
    intro i _ y
    apply card_le_one.mpr
    intro a ha b hb
    exact inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  simp only [card_univ,sz,mul_one] at h
  exact ⟨h.1,le_trans (Nat.add_le_add_left non _) h.2⟩

-- Lex order with large indices dominant. Bound an exponent vector by x^k.
def earlier (a b : ℕ → ℕ) := a=b ∨ ∃ j,a j<b j ∧ ∀ i,j < i → a i=b i

theorem pure (x k : ℕ) (a : ℕ → ℕ) (h : earlier a (fun i => if i=x then k else 0)) :
    (∀ i,x < i → a i=0) ∧ a x≤k ∧ (a x=k → a=(fun i => if i=x then k else 0)) := by
  rcases h with rfl|⟨j,t,u⟩
  · exact ⟨fun i hi => if_neg (by omega),by simp,by simp⟩
  have e : j=x := by dsimp only at t;split at t <;> omega
  subst j
  simp only [if_true] at t
  exact ⟨fun i hi => (u i hi).trans (if_neg (by omega)),by omega,by omega⟩

theorem rule (t r : ℤ) (h : (r-t-1)*(r-t-2)=0) :
    r^2=(2*t+3)*r-t^2-3*t-2 := by linarith

theorem slack {e L n₀ z : ℝ} (ep : 0<e) (h : 0≤n₀)
    (big : 2*(n₀+1)≤e*L) (poly : z≤e*L) :
    (1/2-e)*(n₀+2*L+2)+n₀+z<L := by nlinarith

theorem masks (b f g : ℤ) (h : b=0 ∨ b=1) :
    ((1-b)*f)*(b*g)=0 := by rcases h with rfl|rfl <;> simp
end CrossOrd122
