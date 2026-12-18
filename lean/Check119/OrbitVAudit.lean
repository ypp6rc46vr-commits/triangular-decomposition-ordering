import Check119.OrbitVChoice
namespace Orbit119
noncomputable section
open Polynomial Finset

theorem firstMin {m : ℕ} (hm : 4 ≤ m) (b : Bool) :
    IsLeast {d | ∃ (F : ℚ[X]) (G : Polynomial ℚ[X]),
      F.Monic ∧ G.Monic ∧ 0 < F.natDegree ∧ 0 < G.natDegree ∧
      (∀ x y,pairSol F G x y ↔ read m b x y) ∧ F.natDegree=d}
      (if b then N m else m-1) := by
  obtain ⟨u,v,_⟩ := base_spec m b
  have ns := Nstrict hm
  constructor
  · have pos : 0 < (base m b).natDegree := by rw [v];split <;> omega
    cases b
    · obtain ⟨G,g,d,e⟩ := lowFirst m
      exact ⟨_,_,u,g,pos,by rw [d];exact Lpos m,e,v⟩
    obtain ⟨G,g,d,e⟩ := highFirst m
    exact ⟨_,_,u,g,pos,by omega,e,v⟩
  rintro _ ⟨F,G,a,_,_,_,e,rfl⟩
  have lb := base_bound m b (F.map (algebraMap ℚ ℂ)) (a.map _).ne_zero
    (fun x y t => by rw [eval_map,←aeval_def];exact ((e x y).mpr t).1)
  rwa [natDegree_map] at lb

theorem cubic (t : ℕ) :
    6*(t+3).choose 3=(t+1)*(t+2)*(t+3) := by
  have h := Nat.succ_mul_choose_eq (t+2) 2
  have e := Nat.succ_mul_choose_eq (t+1) 1
  rw [Nat.choose_one_right] at e
  change (t+3)*(t+2).choose 2=(t+3).choose 3*3 at h
  change (t+2)*(t+1)=(t+2).choose 2*2 at e
  calc
    _ = (t+3).choose 3*3*2 := by ring
    _ = (t+3)*((t+2).choose 2*2) := by rw [← h];ring
    _ = _ := by rw [←e];ring

theorem N_le (m : ℕ) : N m ≤ m*m := by
  calc
    _ ≤ ∑ _i ∈ idx m,m := sum_le_sum fun _ hi => (mem_Icc.mp hi).2
    _ = (m-1)*m := by simp [idx_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem greedyGap (C : ℕ) : ∃ m : ℕ, 4 ≤ m ∧ m-1 < N m ∧ C*N m < L m := by
  let t := 24*C+1
  let m := t+4
  have hm : 4 ≤ m := by unfold m;omega
  have n := Nstrict hm
  have r : C*(m*m) < (m-1).choose 3 := by
    have eq : m-1=t+3 := by unfold m;omega
    rw [eq]
    apply Nat.lt_of_mul_lt_mul_left (a:=6)
    rw [cubic]
    unfold m t
    linarith only [Nat.zero_le C,Nat.zero_le (C^2),Nat.zero_le (C^3)]
  exact ⟨m,hm,by omega,(Nat.mul_le_mul_left C (N_le m)).trans_lt
    (r.trans_le (choose_le_L (by omega) _ (by unfold m;omega)))⟩
end
end Orbit119
#print axioms Orbit119.minimax
#print axioms Orbit119.coverPeak
#print axioms Orbit119.exactChain
#print axioms Orbit119.rootDiv
#print axioms Orbit119.bothOrders
#print axioms Orbit119.bestRat
#print axioms Orbit119.bestComplex
#print axioms Orbit119.four_spec
#print axioms Orbit119.exponential
#print axioms Orbit119.firstMin
#print axioms Orbit119.bestRatSide
#print axioms Orbit119.bestComplexSide
#print axioms Orbit119.greedyGap
