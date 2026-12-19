import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Half122
open Finset
variable {I J : Type}

def price (c : I → ℕ) (u : I → Bool) (i : I) := if u i then c i else 0

theorem budget (O : Finset I) (c e : I → ℕ) (u v : I → Bool)
    (best : ∑ i∈O,price c v i ≤ ∑ i∈O,price c u i)
    (step : ∀ i∈O,e i≤c i ∧ (u i=true → e i=1) ∧ (v i=false → 2*e i≤c i)) :
    ∑ i∈O.filter (fun i => 1<e i),e i ≤ (∑ i∈O,c i)/2 := by
  have l (i : I) (hi : i∈O) :
      2*(if 1<e i then e i else 0)+price c u i≤c i+price c v i := by
    obtain ⟨a,b,d⟩ := step i hi
    cases p : u i <;> cases q : v i <;> simp [price,p,q] at * <;> try split_ifs
    all_goals omega
  have h := sum_le_sum l
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter] at h
  omega

theorem bridge (O : Finset I) (P : Finset J) (e : I → ℕ) (b : J → ℕ)
    (pos : ∀ i∈O,0<e i)
    (witness : ∀ j∈P,∃ i∈O,b j ∣ e i) :
    P.lcm b ∣ (O.filter fun i => 1<e i).lcm e := by
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨i,hi,k⟩ := witness j hj
  by_cases a : 1<e i
  · exact k.trans (Finset.dvd_lcm (mem_filter.mpr ⟨hi,a⟩))
  rw [show e i=1 by have := pos i hi;omega] at k
  exact k.trans (one_dvd _)

theorem layer (O : Finset I) (P : Finset J) (c e : I → ℕ) (u v : I → Bool)
    (b : J → ℕ) (g : ℕ → ℕ)
    (landau : ∀ S : Finset I,(∀ i∈S,1<e i) → ∀ r,(∑ i∈S,e i)≤r → S.lcm e≤g r)
    (best : ∑ i∈O,price c v i ≤ ∑ i∈O,price c u i)
    (step : ∀ i∈O,e i≤c i ∧ (u i=true → e i=1) ∧ (v i=false → 2*e i≤c i))
    (pos : ∀ i∈O,0<e i) (witness : ∀ j∈P,∃ i∈O,b j ∣ e i) :
    P.lcm b≤g ((∑ i∈O,c i)/2) := by
  apply le_trans _ (landau _ (fun i hi => (mem_filter.mp hi).2) _
    (budget O c e u v best step))
  apply Nat.le_of_dvd _ (bridge O P e b pos witness)
  exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi =>
    (pos i (mem_filter.mp hi).1).ne')

-- A collision in a transitive orbit propagates to every coordinate fiber.
theorem double {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (move : ∀ a b : X,∃ p : X ≃ X,p a=b ∧
      ∀ x y,f x=f y → f (p x)=f (p y)) (collide : ¬ Function.Injective f) :
    2*(univ.image f).card≤Fintype.card X := by
  classical
  unfold Function.Injective at collide
  push Not at collide
  obtain ⟨x,y,eq,ne⟩ := collide
  have E := sum_card_fiberwise_eq_card_filter (univ : Finset X) (univ.image f) f
  rw [filter_true_of_mem (fun x hx => mem_image_of_mem f hx)] at E
  rw [← card_univ,← E]
  have l (z : Y) (hz : z∈univ.image f) : 2≤(univ.filter fun a => f a=z).card := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    obtain ⟨p,rfl',h⟩ := move x b
    subst b
    exact one_lt_card.mpr ⟨p x,by simp,p y,by simp [(h x y eq).symm],p.injective.ne ne⟩
  simpa [mul_comm] using sum_le_sum l
end Half122
