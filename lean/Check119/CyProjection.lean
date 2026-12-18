import Check119.CyRead
namespace Cycle119
open Finset
variable {n : ℕ} [NeZero n]

def grid (a : Fin (2^n)) : ℚ := 1 + (a.val:ℚ)/((2:ℚ)^n-1)

theorem grid_pos (a : Fin (2^n)) : 0 < grid a := by
  have d : 0 < (2:ℚ)^n-1 := sub_pos.mpr (by exact_mod_cast large n)
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) d.le)

theorem grid_inj : Function.Injective (grid (n:=n)) := by
  intro a b h
  have d : 0 < (2:ℚ)^n-1 := sub_pos.mpr (by exact_mod_cast large n)
  exact Fin.ext (Nat.cast_injective (div_left_inj' d.ne' |>.mp (add_left_cancel h)))

theorem projection (j : Fin n) (w : Fin n → Fin 2) :
    (decode w).val j = (grid (read j w):ℂ) := by
  have a := telescope ((decode w).val - fun _ => 1) j
  have o : step (fun _ : Fin n => 1) = fun _ => 1 := by
    funext i
    change (2:ℂ)*1-1=1
    norm_num
  rw [map_sub,o] at a
  simp only [Pi.sub_apply,digits,add_sub_cancel_right] at a
  have h : ((read j w).val:ℂ) = ∑ i, ((w (back j i)).val:ℂ)*2^i.val := by
    unfold read
    rw [Equiv.trans_apply,finFunctionFinEquiv_apply]
    push_cast
    rfl
  unfold grid
  push_cast
  rw [h,a,mul_comm,mul_div_cancel_right₀ _ (denom n)]
  ring

abbrev Point (n : ℕ) [NeZero n] := {x : Fin n → ℂ // Solves x}
noncomputable def number (j : Fin n) : Point n ≃ Fin (2^n) := decode.symm.trans (read j)
noncomputable def coord (j : Fin n) (x : Point n) := grid (number j x)

theorem coord_cast (j : Fin n) (x : Point n) : (coord j x:ℂ) = x.val j := by
  unfold coord number
  rw [Equiv.trans_apply,← projection,Equiv.apply_symm_apply]

theorem coord_inj (j : Fin n) : Function.Injective (coord j) :=
  grid_inj.comp (number j).injective

noncomputable instance pointFinite : Fintype (Point n) := Fintype.ofEquiv _ decode

theorem size (n : ℕ) [NeZero n] : Fintype.card (Point n) = 2^n :=
  (Fintype.card_congr (number (0:Fin n))).trans (Fintype.card_fin _)

theorem A (n : ℕ) [NeZero n] :
    Fintype.card (Point n) = 2^n ∧
    (∀ j : Fin n, ∀ x : Point n, 0 < coord j x ∧ (coord j x:ℂ) = x.val j) ∧
    ∀ j : Fin n, Function.Bijective (fun x : Point n => (⟨x.val j, by
      exact ⟨number j x,coord_cast j x⟩⟩ : Set.range (fun a : Fin (2^n) => (grid a:ℂ)))) := by
  refine ⟨size n,fun j x => ⟨grid_pos _,coord_cast j x⟩,fun j => ⟨?_,?_⟩⟩
  · intro x y e
    apply coord_inj j
    apply Rat.cast_injective (α:=ℂ)
    rw [coord_cast,coord_cast]
    exact congrArg (fun z : Set.range (fun a : Fin (2^n) => (grid a:ℂ)) => z.val) e
  rintro ⟨_,a,rfl⟩
  exact ⟨(number j).symm a,Subtype.ext (by
    change ((number j).symm a).val j = (grid a:ℂ)
    rw [← coord_cast,coord,Equiv.apply_symm_apply])⟩
end Cycle119
#print axioms Cycle119.projection
#print axioms Cycle119.coord_inj
#print axioms Cycle119.A
