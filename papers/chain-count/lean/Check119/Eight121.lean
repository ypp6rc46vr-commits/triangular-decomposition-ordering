import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

namespace Eight121
variable {α : Type}
abbrev Lang (α : Type) := List α → Prop

-- A witness chooses children separately at each node. The ambient language
-- need not itself be regular, and is not replaced by a projected product.
def Fits : List ℕ → Lang α → Prop
| [], S => S []
| d::ds, S => ∃ A : Finset α, A.Nonempty ∧ A.card = d ∧
    ∀ x ∈ A, Fits ds (fun w => S (x :: w))

def takeSide (b : Bool) : List Bool → List α → List α
| s::ss, x::xs => if s = b then x :: takeSide b ss xs else takeSide b ss xs
| _, _ => []

def weave (m : List Bool) (S T : Lang α) : Lang α :=
 fun w => S (takeSide true m w) ∧ T (takeSide false m w)

theorem mono {d : List ℕ} {S T : Lang α} (p : ∀ w, S w → T w)
    (h : Fits d S) : Fits d T := by
  induction d generalizing S T with
  | nil => exact p [] h
  | cons x ds ih =>
    obtain ⟨A,ne,c,g⟩ := h
    exact ⟨A,ne,c,fun a ha => ih (fun w => p (a::w)) (g a ha)⟩

theorem prune {m : List Bool} {d : List ℕ} {C S : Lang α} (b : Bool)
    (len : m.length = d.length) (p : ∀ w, C w → S (takeSide b m w))
    (h : Fits d C) : Fits (takeSide b m d) S := by
  induction m generalizing d C S with
  | nil => cases d with
    | nil => exact p [] h
    | cons => simp at len
  | cons s ss ih =>
    cases d with
    | nil => simp at len
    | cons x xs =>
      have len' : ss.length = xs.length := Nat.succ.inj len
      obtain ⟨A,ne,c,g⟩ := h
      by_cases e : s = b
      · rw [takeSide, if_pos e]
        refine ⟨A,ne,c,fun a ha => ih len' ?_ (g a ha)⟩
        intro w hw
        simpa only [takeSide,if_pos e] using p (a::w) hw
      · rw [takeSide, if_neg e]
        obtain ⟨a,ha⟩ := ne
        refine ih len' ?_ (g a ha)
        intro w hw
        simpa only [takeSide,if_neg e] using p (a::w) hw

theorem interleave {m : List Bool} {d : List ℕ} {S T : Lang α}
    (len : m.length = d.length) :
    Fits d (weave m S T) ↔ Fits (takeSide true m d) S ∧ Fits (takeSide false m d) T := by
  constructor
  · exact fun h => ⟨prune true len (fun _ g => g.1) h,prune false len (fun _ g => g.2) h⟩
  induction m generalizing d S T with
  | nil =>
    cases d with
    | nil => exact id
    | cons => simp at len
  | cons s ss ih =>
    cases d with
    | nil => simp at len
    | cons x xs =>
      intro ⟨u,v⟩
      cases s
      · simp only [takeSide, Bool.false_eq_true, if_false, if_true] at u v
        obtain ⟨A,ne,c,g⟩ := v
        exact ⟨A,ne,c,fun a ha => ih (Nat.succ.inj len) (S:=S) (T:=fun w => T (a::w)) ⟨u,g a ha⟩⟩
      · simp only [takeSide, Bool.true_eq_false, if_false, if_true] at u v
        obtain ⟨A,ne,c,g⟩ := u
        exact ⟨A,ne,c,fun a ha => ih (Nat.succ.inj len) (S:=fun w => S (a::w)) (T:=T) ⟨g a ha,v⟩⟩

theorem splitCount {m : List Bool} {d : List ℕ} (len : m.length = d.length) :
    d.prod = (takeSide true m d).prod * (takeSide false m d).prod := by
  induction m generalizing d with
  | nil => cases d <;> simp_all [takeSide]
  | cons s ss ih =>
    cases d with
    | nil => simp at len
    | cons x xs =>
      have h := ih (d:=xs) (Nat.succ.inj len)
      cases s <;> simp [takeSide,h,Nat.mul_assoc,Nat.mul_left_comm]

theorem capacity {m : List Bool} {d : List ℕ} {C S T : Lang α}
    {a b : ℕ} (len : m.length = d.length)
    (p : ∀ w, C w → weave m S T w) (h : Fits d C)
    (left : ∀ e, e.length = (takeSide true m d).length → Fits e S → e.prod ≤ a)
    (right : ∀ e, e.length = (takeSide false m d).length → Fits e T → e.prod ≤ b) :
    d.prod ≤ a*b := by
  obtain ⟨u,v⟩ := (interleave len).mp (mono p h)
  rw [splitCount len]
  exact Nat.mul_le_mul (left _ rfl u) (right _ rfl v)

abbrev D := Fin 4
def count (p : D → Bool) := (Finset.univ.filter (fun x => p x = true)).card
theorem cover (p : D → Bool) (A : Finset D) (h : ∀ x ∈ A, p x = true) :
    A.card ≤ count p :=
  Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,h x hx⟩)

abbrev Table := D → D → D → Bool
def triples (f : Table) : Lang D
| [x,y,z] => f x y z = true
| _ => False

def height (f : Table) (b c : ℕ) :=
  count (fun x => decide (b ≤ count (fun y => decide (c ≤ count (f x y)))))

theorem bounds (f : Table) (a b c : ℕ) (h : Fits [a,b,c] (triples f)) :
    0 < b ∧ b < 5 ∧ 0 < c ∧ c < 5 ∧ a ≤ height f b c := by
  obtain ⟨X,hX,rfl,p⟩ := h
  obtain ⟨x,hx⟩ := hX
  obtain ⟨Y,hY,rfl,q⟩ := p x hx
  obtain ⟨y,hy⟩ := hY
  obtain ⟨Z,hZ,rfl,_⟩ := q y hy
  have sz (A : Finset D) : A.card < 5 := by
    have ha := Finset.card_le_univ A
    simpa [D] using Nat.lt_succ_of_le ha
  refine ⟨Finset.card_pos.mpr ⟨y,hy⟩,sz _,Finset.card_pos.mpr hZ,sz _,cover _ _ ?_⟩
  intro i hi
  obtain ⟨J,_,e,t⟩ := p i hi
  apply decide_eq_true
  rw [← e]
  refine cover _ _ ?_
  intro j hj
  obtain ⟨K,_,k,w⟩ := t j hj
  apply decide_eq_true
  rw [← k]
  exact cover _ _ w

-- X,Y encoded by the order -1,0,1,2. Selector coded by 0,1.
def eight (b x y : D) : Bool :=
 (b==0 && ((y==1 && (x==1 || x==2)) || (y==2 && (x==0 || x==3)))) ||
 (b==1 && ((x==1 && (y==1 || y==2)) || (x==2 && (y==0 || y==3))))

def variants : Fin 3 → Table
| 0 => eight
| 1 => fun x b y => eight b x y
| _ => fun x y b => eight b x y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem finiteCap : ∀ i : Fin 3, ∀ b c : Fin 4,
    height (variants i) (b.val+1) (c.val+1) * ((b.val+1)*(c.val+1)) ≤ 4 := by
  decide +kernel

theorem upper (i : Fin 3) (a b c : ℕ) (h : Fits [a,b,c] (triples (variants i))) :
    a*(b*c) ≤ 4 := by
  obtain ⟨pb,ub,pc,uc,k⟩ := bounds _ _ _ _ h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pb)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pc)
  exact (Nat.mul_le_mul_right _ k).trans (finiteCap i ⟨b,by omega⟩ ⟨c,by omega⟩)

def reg (f : Table) (a b c : ℕ) : Prop :=
  count (fun x => decide (0 < count (fun y => decide (0 < count (f x y))))) = a ∧
  (∀ x, count (fun y => decide (0 < count (f x y))) ∈ ([0,b] : List ℕ)) ∧
  (∀ x y, count (f x y) ∈ ([0,c] : List ℕ))

instance (f : Table) (a b c : ℕ) : Decidable (reg f a b c) := by
  unfold reg; infer_instance

theorem witness (f : Table) {a b c : ℕ} (h : reg f a b c) (ha : 0 < a) :
    Fits [a,b,c] (triples f) := by
  obtain ⟨rfl,h,g⟩ := h
  refine ⟨_,Finset.card_pos.mp ha,rfl,?_⟩
  intro x hx
  have p := of_decide_eq_true (Finset.mem_filter.mp hx).2
  have e := h x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  refine ⟨_,Finset.card_pos.mp p,e.resolve_left (Nat.ne_of_gt p),?_⟩
  intro y hy
  have q := of_decide_eq_true (Finset.mem_filter.mp hy).2
  have t := g x y
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  exact ⟨_,Finset.card_pos.mp q,t.resolve_left (Nat.ne_of_gt q),fun _ hz => (Finset.mem_filter.mp hz).2⟩

def A (b x y : D) : Bool :=
  eight b x y && ((b==0 && y==2) || (b==1 && ((x==1 && y==1) || (x==2 && y==0))))
def B (b x y : D) : Bool := eight b x y && !(A b x y)
def reorder (f : Table) : Fin 3 → Table
| 0 => f
| 1 => fun x b y => f b x y
| _ => fun x y b => f b x y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem partition : ∀ i : Fin 3,
    (∀ x y z, variants i x y z = (reorder A i x y z || reorder B i x y z) ∧
      (reorder A i x y z && reorder B i x y z) = false) ∧
    reg (reorder A i) (if i=0 then 2 else 4) (if i=0 then 2 else 1) 1 ∧
    reg (reorder B i) 2 2 1 := by
  decide +kernel

theorem symmetry : ∀ b x y : D, b ≤ 1 → eight b x y = eight (1-b) y x := by
  decide +kernel

theorem rareCap (r N c : ℕ) (rare : 8*r ≤ N) (branch : c ≤ 3*r) : 2*c ≤ N := by
  omega

theorem powerCap {a k : ℕ} (h : 2^a < (2:ℕ)^k) : 2*2^a ≤ (2:ℕ)^k := by
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge (fun u => h.not_ge (Nat.pow_le_pow_right (by decide) u)))

theorem chainCount (n m : ℕ) (total : 8^n ≤ m * 4^n) : 2^n ≤ m := by
  rw [show 8 = 2*4 by rfl, Nat.mul_pow] at total
  exact Nat.le_of_mul_le_mul_right total (Nat.pow_pos (by decide))

end Eight121
