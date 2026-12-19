import Check119.OrbitVDiv
namespace Orbit119
noncomputable section
open Polynomial Finset

def idx (m : ℕ) := Icc 2 m
def L (m : ℕ) := (idx m).lcm id
def oneSide (m : ℕ) (x y : ℂ) : Prop := ∃ i ∈ idx m,x=i ∧ y^i=2
def target (m : ℕ) (x y : ℂ) := oneSide m x y ∨ oneSide m y x

theorem target_at {m i : ℕ} (hi : i ∈ idx m) (y : ℂ) :
    target m i y ↔ y^i=2 := by
  constructor
  · rintro (⟨j,_,e,t⟩|⟨j,hj,_,t⟩)
    · rw [Nat.cast_injective (R:=ℂ) e];exact t
    have r : i^j=2 := by exact_mod_cast t
    have a := (mem_Icc.mp hi).1
    have b := (mem_Icc.mp hj).1
    have q : 4 ≤ i^j := by
      calc
        4 = 2^2 := by decide
        _ ≤ i^2 := Nat.pow_le_pow_left a _
        _ ≤ i^j := Nat.pow_le_pow_right (by omega) b
    omega
  exact fun e => Or.inl ⟨i,hi,rfl,e⟩

def ratSpec (G : Polynomial ℚ[X]) (x : ℂ) : ℂ[X] :=
  G.map (aeval x).toRingHom

theorem ratSpec_at (G : Polynomial ℚ[X]) (i : ℕ) :
    (G.map (evalRingHom (i:ℚ))).map (algebraMap ℚ ℂ)=ratSpec G i := by
  rw [Polynomial.map_map,ratSpec]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q;simp
  simp

def pairSol (F : ℚ[X]) (G : Polynomial ℚ[X]) (x y : ℂ) : Prop :=
  aeval x F=0 ∧ (ratSpec G x).eval y=0

theorem everyDiv {m : ℕ} {F : ℚ[X]} {G : Polynomial ℚ[X]}
    (mon : G.Monic) (e : ∀ x y,pairSol F G x y ↔ target m x y)
    (i : ℕ) (hi : i ∈ idx m) : i ∣ G.natDegree := by
  have pos : 0 < i := by have := (mem_Icc.mp hi).1;omega
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (2:ℂ) pos
  have first := ((e i w).mpr ((target_at hi w).mpr hw)).1
  rw [←mon.natDegree_map (evalRingHom (i:ℚ))]
  apply rootDiv pos _ (mon.map _)
  intro z hz
  rw [ratSpec_at] at hz
  exact (target_at hi z).mp ((e i z).mp ⟨first,hz⟩)

theorem bothOrders {m : ℕ} {F : ℚ[X]} {G : Polynomial ℚ[X]}
    (mon : G.Monic) (pos : 0 < G.natDegree)
    (e : (∀ x y,pairSol F G x y ↔ target m x y) ∨
         (∀ x y,pairSol F G y x ↔ target m x y)) :
    (∀ i ∈ idx m,i ∣ G.natDegree) ∧ L m ∣ G.natDegree ∧ L m ≤ G.natDegree := by
  have t : ∀ x y,pairSol F G x y ↔ target m x y := by
    rcases e with a|a
    · exact a
    intro x y
    rw [a,target,target,or_comm]
  have d := everyDiv mon t
  have l : L m ∣ G.natDegree := lcm_dvd d
  exact ⟨d,l,Nat.le_of_dvd pos l⟩

end
end Orbit119
#print axioms Orbit119.target_at
#print axioms Orbit119.ratSpec_at
#print axioms Orbit119.everyDiv
#print axioms Orbit119.bothOrders
