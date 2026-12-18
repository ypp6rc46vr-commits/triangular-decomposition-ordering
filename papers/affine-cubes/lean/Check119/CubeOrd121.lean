import Check119.Order122Search
import Check119.Cube121High
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Equiv.Basic
namespace CubeOrd121

theorem recolor {V : Type} (G : V → V → Prop) (c : V → Fin 3)
    (ok : ∀ x y,G x y → c x≠c y) (v : V) (j : Fin 3) :
    ∃ f : V → Fin 3, f v=j ∧ ∀ x y,G x y → f x≠f y := by
  refine ⟨Equiv.swap (c v) j ∘ c,by simp,?_⟩
  exact fun x y h => (Equiv.swap (c v) j).injective.ne (ok x y h)

theorem uncross {P T S U V : ℚ} (h : 1<P)
    (a : U=P*T+S) (b : V=P*S+T) :
    (P*U-V)/(P^2-1)=T ∧ (P*V-U)/(P^2-1)=S := by
  have c : P^2-1≠0 := by nlinarith
  constructor <;> apply (div_eq_iff c).mpr <;> rw [a,b] <;> ring

-- Append a new least significant sign.
def digit : ℕ → ℤ → Prop
  | 0,t => t=0
  | l+1,t => ∃ s,digit l s ∧ (t=2*s-1 ∨ t=2*s+1)

theorem encode (l : ℕ) (t : ℤ) :
    digit l t ↔ ∃ j : ℤ,0≤j ∧ j<2^l ∧ t=2*j-2^l+1 := by
  induction l generalizing t with
  | zero => rw [digit,pow_zero];constructor
            · intro h;exact ⟨0,by omega⟩
            rintro ⟨j,h⟩;omega
  | succ l ih =>
    rw [digit,pow_succ]
    constructor
    · rintro ⟨s,h,e⟩
      obtain ⟨j,a,b,d⟩ := (ih s).mp h
      rcases e with e|e
      · exact ⟨2*j,by omega⟩
      exact ⟨2*j+1,by omega⟩
    rintro ⟨j,a,b,d⟩
    exact ⟨2*(j/2)-2^l+1,(ih _).mpr ⟨j/2,by omega⟩,by omega⟩

theorem both (l : ℕ) (r : ℤ) :
    (∃ t,digit l t ∧ (r=t-1 ∨ r=t+1)) ↔ ∃ j : ℤ,0≤j ∧ j≤2^l ∧ r=2*j-2^l := by
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨j,a,b,d⟩ := (encode l t).mp h
    rcases e with e|e
    · exact ⟨j,by omega⟩
    exact ⟨j+1,by omega⟩
  rintro ⟨j,a,b,d⟩
  have H : (0:ℤ)<2^l := by positivity
  by_cases z : j=0
  · exact ⟨2*0-2^l+1,(encode l _).mpr ⟨0,by omega⟩,by omega⟩
  exact ⟨2*(j-1)-2^l+1,(encode l _).mpr ⟨j-1,by omega⟩,by omega⟩

theorem fixed (l : ℕ) (s : ℤ) :
    Function.Injective (fun j : Fin (2^l) => 2*(j.val:ℤ)-2^l+1+s) := by
  intro i j e
  apply Fin.ext;dsimp at e;omega

theorem decode {I B : Type} (code : I → B → Bool) (live : I → Prop)
    (v : I) (hv : live v) (unique : ∀ i,live i → i=v)
    (first : B → Bool) (ok : ∀ j,¬∃ i,live i ∧ code i j=first j) :
    (fun j => !(first j))=code v ∧
    ∀ i,live i → code i=code v := by
  constructor
  · funext j
    have h : code v j≠first j := fun e => ok j ⟨v,hv,e⟩
    cases a : first j <;> cases b : code v j <;> simp_all
  exact fun i h => congrArg code (unique i h)

theorem prune {I : Type} [DecidableEq I] (batch ret : Finset I) (live : I → Prop)
    (size : ret.card<batch.card)
    (hit : ∀ v∈batch,live v → (∀ i∈batch,live i → i=v) → v∈ret) :
    ∃ j∈batch, j∉ret ∧ (batch.erase j).card+1=batch.card ∧
      ((∃ i∈batch.erase j,live i) ↔ ∃ i∈batch,live i) := by
  obtain ⟨j,hj,out⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  refine ⟨j,hj,out,Finset.card_erase_add_one hj,?_⟩
  constructor
  · rintro ⟨i,h,g⟩;exact ⟨i,(Finset.mem_erase.mp h).2,g⟩
  rintro ⟨i,hi,g⟩
  by_contra bad
  have eq (k) (hk : k∈batch) (e : live k) : k=j :=
    by_contradiction fun a => bad ⟨k,Finset.mem_erase.mpr ⟨a,hk⟩,e⟩
  exact out (hit j hj (eq i hi g ▸ g) eq)

theorem isolate {s m p : ℚ} (h : 0<s) (a : 2*s≤m) (b : m<4*s)
    (bound : s/m-s*(s-1)/(m*m)≤p) : 1/8≤p := by
  have g : 0<m := by linarith
  apply le_trans _ bound
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b.le)]

theorem factorial (n : ℕ) :
    (n:ℤ)-n*((n:ℤ)-1)≤if n=1 then 1 else 0 := by
  split
  · subst n;decide
  rcases (show n=0 ∨ 2≤n by omega) with h|h
  · subst n;decide
  nlinarith [(show (2:ℤ)≤n by omega)]

-- Prefix predicates already restricted to the respective blocks.
theorem productFiber {I : Type} {X : I → Type} {Y : Type}
    (pref : ∀ i,X i → Prop) (p : ∀ i,X i) (hp : ∀ i,pref i (p i))
    (k : I) (row : X k → Y) (v : Y) :
    (∃ x : ∀ i,X i,(∀ i,pref i (x i)) ∧ row (x k)=v) ↔
    ∃ z,pref k z ∧ row z=v := by
  classical
  constructor
  · rintro ⟨x,h,e⟩;exact ⟨x k,h k,e⟩
  rintro ⟨z,h,e⟩
  refine ⟨Function.update p k z,?_,by simpa using e⟩
  intro i
  by_cases a : i=k
  · subst i;simpa using h
  simpa [Function.update_of_ne a] using hp i

theorem threshold (s : Bool → Prop) (W L : ℕ) (i : Bool)
    (lower : s i → 2^L≤W) (good : W<2^L) :
    s (!i) ↔ ∃ j,s j := by
  exact Order122.later s (some i) (fun _ => ⟨i,rfl,fun h => (not_le.mpr good) (lower h)⟩)
end CubeOrd121
