import Check119.OrbitVCRT
namespace Orbit119
noncomputable section
open Polynomial Finset
def back (D : ℕ) (a : J) : ℚ[X] :=
  if a.2 then (X-C (a.1:ℚ))^D else (X^a.1-C 2)^(D/a.1)

theorem Lpos (m : ℕ) : 0 < L m := by
  apply Nat.pos_of_ne_zero
  apply lcm_ne_zero_iff.mpr
  intro x h
  have q := (mem_Icc.mp h).1
  change x≠0
  omega

theorem back_spec {m : ℕ} (a : J) (h : a ∈ cells m) :
    (back (L m) a).Monic ∧ (back (L m) a).natDegree=L m ∧
      ∀ y : ℂ,aeval y (back (L m) a)=0 ↔ extendsAt a y := by
  have ha := cell_mem.mp h
  have hi := (mem_Icc.mp ha).1
  have hp := Lpos m
  have eq := Nat.div_mul_cancel (show a.1 ∣ L m from dvd_lcm (f:=id) ha)
  have np : L m/a.1≠0 := by
    intro q
    rw [q,zero_mul] at eq
    omega
  unfold back extendsAt
  split
  · refine ⟨(monic_X_sub_C _).pow _,by rw [natDegree_pow,natDegree_X_sub_C,mul_one],?_⟩
    intro y
    rw [map_pow,pow_eq_zero_iff hp.ne']
    simp [sub_eq_zero]
  refine ⟨(monic_X_pow_sub_C _ (by omega)).pow _,by rw [natDegree_pow,natDegree_X_pow_sub_C,eq],?_⟩
  intro y
  rw [map_pow,pow_eq_zero_iff np]
  simp [sub_eq_zero]

theorem ratAchieve (m : ℕ) :
    ∃ G : Polynomial ℚ[X],G.Monic ∧ G.natDegree=L m ∧
      ∀ x y,pairSol (first m) G x y ↔ target m x y := by
  obtain ⟨G,g,d,t⟩ := crtMonic (cells m) factor (@coFactors m) (L m) (back (L m))
    (fun a ha => ⟨(back_spec a ha).1,(back_spec a ha).2.1⟩)
  refine ⟨G,g,d,?_⟩
  intro x y
  have b (a : J) (ha : a ∈ cells m) (e : belongs a x) :
      (ratSpec G x).eval y=0 ↔ extendsAt a y := by
    rw [ratSpec,t a ha x ((factor_eval a x).mpr e),eval_map,←aeval_def]
    exact (back_spec a ha).2.2 y
  rw [pairSol,(first_spec m).2.2.2 x,target_iff]
  constructor
  · rintro ⟨⟨a,ha,e⟩,z⟩
    exact ⟨a,ha,e,(b a ha e).mp z⟩
  rintro ⟨a,ha,e,z⟩
  exact ⟨⟨a,ha,e⟩,(b a ha e).mpr z⟩

theorem size_ge {m : ℕ} (hm : 2 ≤ m) : m+1 ≤ size m :=
  single_le_sum (f:=fun i => i+1) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hm,le_rfl⟩)

def ordered (b : Bool) (m : ℕ) (x y : ℂ) := if b then target m y x else target m x y

theorem order_equiv (b : Bool) (m : ℕ) (x y : ℂ) : ordered b m x y ↔ target m x y := by
  cases b
  · exact Iff.rfl
  exact or_comm

theorem bestRat {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    IsLeast {d | ∃ (F : ℚ[X]) (G : Polynomial ℚ[X]),
      F.Monic ∧ G.Monic ∧ 0 < F.natDegree ∧ 0 < G.natDegree ∧
      (∀ x y,pairSol F G x y ↔ ordered b m x y) ∧ max F.natDegree G.natDegree=d}
      (max (size m) (L m)) := by
  obtain ⟨G,g,d,h⟩ := ratAchieve m
  obtain ⟨u,v,_⟩ := first_spec m
  have s := size_ge hm
  refine ⟨⟨first m,G,u,g,by omega,by rw [d];exact Lpos _,
    fun x y => (h x y).trans (order_equiv _ _ _ _).symm,by rw [v,d]⟩,?_⟩
  rintro _ ⟨F,Q,a,q,_,p,e,rfl⟩
  have r (x y : ℂ) := (e x y).trans (order_equiv _ _ _ _)
  have le := firstBound (m:=m) (F.map (algebraMap ℚ ℂ)) (a.map _).ne_zero
    (fun x y t => by rw [eval_map,←aeval_def];exact ((r x y).mpr t).1)
  rw [natDegree_map] at le
  exact max_le_max le (bothOrders q p (Or.inl r)).2.2
end
end Orbit119
#print axioms Orbit119.back_spec
#print axioms Orbit119.ratAchieve
#print axioms Orbit119.bestRat
