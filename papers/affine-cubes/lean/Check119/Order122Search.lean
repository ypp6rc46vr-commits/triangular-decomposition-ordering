import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
namespace Order122

abbrev Color := {p : Bool × Bool // p≠(false,false)}

theorem colors : Fintype.card Color=3 := by decide

-- Flipping the distinguished square root is fixed throughout.
theorem coloring {V : Type} (edge : V → V → Prop) :
    (∃ x y : V → Bool,(∀ i,x i=true ∨ y i=true) ∧
      ∀ i j,edge i j → x i≠x j ∨ y i≠y j) ↔
    ∃ c : V → Color,∀ i j,edge i j → c i≠c j := by
  constructor
  · rintro ⟨x,y,h,g⟩
    refine ⟨fun i => ⟨(x i,y i),?_⟩,?_⟩
    · intro e
      simp at e
      rcases h i with a|a <;> simp [a] at e
    intro i j ij eq
    have d := congrArg Subtype.val eq
    simp at d
    exact (g i j ij).elim (fun h => h d.1) (fun h => h d.2)
  rintro ⟨c,h⟩
  refine ⟨fun i => (c i).val.1,fun i => (c i).val.2,?_,?_⟩
  · intro i
    by_contra! bad
    exact (c i).property (Prod.ext (by simpa using bad.1) (by simpa using bad.2))
  intro i j ij
  by_contra! bad
  exact h i j ij (Subtype.ext (Prod.ext bad.1 bad.2))

theorem someChoice {M : Type} (fixed : M → Bool → Prop) :
    (∃ pick : M → Bool,∀ m,fixed m (pick m)) ↔
    ∀ m,fixed m false ∨ fixed m true := by
  classical
  constructor
  · rintro ⟨p,h⟩ m
    specialize h m
    cases e : p m <;> rw [e] at h <;> tauto
  intro h
  refine ⟨fun m => if fixed m false then false else true,?_⟩
  intro m
  dsimp only
  specialize h m
  split <;> tauto

theorem extension (cost : Bool → ℕ) (sat : Bool → Prop)
    (necessary : ∀ b,cost b≤3 → ¬sat b)
    (sufficient : ∀ b,¬sat b → cost b≤3) (b : Bool) :
    cost b≤3 ↔ ¬sat b := ⟨necessary b,sufficient b⟩

-- The oracle returns the EARLIER side, or none for any malformed output.
def keep (r : Option Bool) := !(r.getD false)
def promise (s : Bool → Prop) (r : Option Bool) :=
  (∃ i,¬s i) → ∃ j,r=some j ∧ ¬s j

theorem later (s : Bool → Prop) (r : Option Bool) (ok : promise s r) :
    s (keep r) ↔ ∃ j,s j := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨b,h⟩
  by_contra bad
  obtain ⟨j,rfl,n⟩ := ok ⟨_,bad⟩
  cases b <;> cases j <;> simp [keep] at * <;> contradiction

def has (P : List Bool → Prop) (n : ℕ) := ∃ l : List Bool,l.length=n ∧ P l
abbrev Query := (List Bool → Prop) → ℕ → Option Bool

def find (ask : Query) (P : List Bool → Prop) : ℕ → List Bool
  | 0 => []
  | n+1 => let v := keep (ask P n);v :: find ask (fun l => P (v::l)) n

theorem search (ask : Query)
    (good : ∀ P n,promise (fun b => has (fun l => P (b::l)) n) (ask P n))
    (P : List Bool → Prop) (n : ℕ) :
    (find ask P n).length=n ∧ (P (find ask P n) ↔ has P n) := by
  induction n generalizing P with
  | zero => simp [find,has]
  | succ n ih =>
    let v := keep (ask P n)
    obtain ⟨a,b⟩ := ih (fun l => P (v::l))
    have step := later _ _ (good P n)
    rw [find]
    refine ⟨by simpa [v] using congrArg Nat.succ a,b.trans (step.trans ?_)⟩
    constructor
    · rintro ⟨i,l,h,e⟩
      exact ⟨i::l,by simp [h],e⟩
    rintro ⟨_|⟨i,l⟩,h,e⟩
    · simp at h
    exact ⟨i,l,by simpa using h,e⟩

theorem strictRatio {C : ℕ} (h : 3*C<4*3) : C≤3 := by omega

theorem boundary : 3*4≤4*3 ∧ ¬ (4:ℕ)≤3 := by decide

theorem bits {k A B : ℕ} (a : A≤3*(2^k)^2) (b : B≤3*(2^k)^2) :
    4*A*B≤2^(6+4*k) := by
  calc
    _ ≤ 4*(3*(2^k)^2)*(3*(2^k)^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b
    _ = 36*(2^k)^4 := by ring
    _ ≤ 64*(2^k)^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [pow_add,mul_comm 4 k,pow_mul];rfl

-- If there is a feasible side it is precisely a noncolourable graph.
theorem promised (s : Bool → Prop) (can : Bool → Prop)
    (nec : ∀ b,can b → ¬s b) (suff : ∀ b,¬s b → can b)
    (r : Option Bool) (ok : (∃ b,can b) → ∃ i,r=some i ∧ can i) : promise s r := by
  rintro ⟨b,h⟩
  obtain ⟨i,e,p⟩ := ok ⟨b,suff b h⟩
  exact ⟨i,e,nec i p⟩
end Order122
