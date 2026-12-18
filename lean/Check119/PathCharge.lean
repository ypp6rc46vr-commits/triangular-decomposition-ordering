import Check119.PathChain
import Check119.FnCharge
namespace Path119
open Fn119 Finset
variable {n : ℕ} {B : Type} [Fintype B] (τ : Equiv.Perm (Fin n))
def Obs (x : ℕ → ℂ) (i : Fin n) := x ((τ i).val+1)

omit [Fintype B] in
theorem charged (p : B → (i : Fin n) → Main i) (h : ∀ x, Solves n x →
    ∃ b, ∀ i, spec (p b i) (Obs τ x) ≠ 0 ∧
      (spec (p b i) (Obs τ x)).eval (Obs τ x i) = 0) :
    Records τ (fun b i => (p b i).natDegree) (fun b i => (p b i).support.card) := by
  let y := fun (a : Fin (2^n)) => Obs τ (fun j => (value a.val j : ℂ))
  refine ⟨fun b a => ∀ i, spec (p b i) (y a) ≠ 0 ∧ (spec (p b i) (y a)).eval (y a i) = 0,
    fun a => h _ (valid _ n), fun i a b => ⟨spec (p b i) (y a),?_⟩⟩
  intro c u eq
  have e : spec (p b i) (y a) = spec (p b i) (y c) := by
    have t : (fun j : {j : Fin n // j < i} => y a j.val) = fun j => y c j.val :=
      funext (fun j => congrArg (fun z : ℚ => (z:ℂ)) (eq _ j.property))
    rw [spec,t];rfl
  rw [e]
  exact ⟨(u i).1,Polynomial.natDegree_map_le,
    card_le_card (Polynomial.support_map_subset _ _),(u i).2⟩
end Path119
#print axioms Path119.charged
