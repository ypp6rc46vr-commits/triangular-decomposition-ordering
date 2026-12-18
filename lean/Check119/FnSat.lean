import Check119.MixTreeCount

namespace Fn119
open Mix119 Finset
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem satPref (x y : Fin n → ℂ) (k : ℕ) (hk : k ≤ n) :
    pref 1 x k = pref 1 y k ↔ ∀ j : Fin n, j.val < k → x j = y j := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    have h : k < n := hk
    rw [pref,pref,List.cons.injEq,ih h.le]
    have a (z : Fin n → ℂ) : atRank 1 z k = z ⟨k,h⟩ := by simp [atRank,h]
    rw [a,a]
    constructor
    · rintro ⟨e,p⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with v|v
      · exact p j v
      rwa [show j = (⟨k,h⟩:Fin n) from Fin.ext v]
    intro e
    exact ⟨e _ (Nat.lt_succ_self k),fun j hj => e j (by omega)⟩

theorem satFiber (S : Finset (Fin n → ℂ)) (i : Fin n) (y : Fin n → ℂ) :
    nextVals 1 S i.val (pref 1 y i.val) =
      (S.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i) := by
  have q (x : Fin n → ℂ) : pref 1 x i.val = pref 1 y i.val ↔ ∀ j, j < i → x j = y j :=
    satPref _ _ _ i.isLt.le
  have a (x : Fin n → ℂ) : atRank 1 x i.val = x i := by simp [atRank]
  simp only [nextVals,q,a]

theorem satBound (S : Finset (Fin n → ℂ)) (ne : S.Nonempty) (f : Fin n → ℕ)
    (pos : ∀ i, 0 < f i)
    (cap : ∀ i (y : Fin n → ℂ), ((S.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i)).card ≤ f i) :
    S.card ≤ ∏ i, f i ∧ (S.card = ∏ i, f i → ∀ i, ∀ y ∈ S,
      ((S.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i)).card = f i) := by
  let F (k : ℕ) := f (if h : k < n then ⟨k,h⟩ else 0)
  have pf (k) : 0 < F k := pos _
  have u (k) (h : k < n) (p) (hp : p ∈ nodes 1 S k) :
      (nextVals 1 S k p).card ≤ F k := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hp
    simpa [F,h,satFiber] using (show (nextVals 1 S (⟨k,h⟩:Fin n).val (pref 1 y (⟨k,h⟩:Fin n).val)).card ≤ f ⟨k,h⟩ by
      rw [satFiber]; exact cap _ _)
  have step (k) (h : k ≤ n) :
      (nodes 1 S k).card ≤ ∏ i ∈ range k, F i ∧
      ((nodes 1 S k).card = ∏ i ∈ range k, F i →
        ∀ j < k, ∀ p ∈ nodes 1 S j, (nextVals 1 S j p).card = F j) := by
    induction k with
    | zero => simp [Mix119.first _ ne]
    | succ k ih =>
      obtain ⟨b,z⟩ := ih (by omega)
      rw [countStep,prod_range_succ]
      have r := sum_le_sum (u k h)
      have e : ∑ _p ∈ nodes 1 S k, F k = (nodes 1 S k).card * F k := by simp
      have v := Nat.mul_le_mul_right (F k) b
      refine ⟨(r.trans_eq e).trans v,fun a j hj => ?_⟩
      have q := (a.ge.trans (r.trans_eq e)).antisymm v
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|eq
      · exact z (Nat.eq_of_mul_eq_mul_right (pf k) q.symm) j lt
      subst j
      exact (sum_eq_sum_iff_of_le (u k h)).mp (a.trans (q.trans e.symm))
  have prod : (∏ i ∈ range n, F i) = ∏ i, f i := by rw [← Fin.prod_univ_eq_prod_range]; simp [F]
  have k := step n le_rfl
  rw [Mix119.last,prod] at k
  refine ⟨k.1,fun e i y hy => ?_⟩
  rw [← satFiber]
  simpa [F] using k.2 e i.val i.isLt _ (mem_image.mpr ⟨y,hy,rfl⟩)

end
end Fn119
#print axioms Fn119.satPref
#print axioms Fn119.satFiber
#print axioms Fn119.satBound

namespace Fn119
open Finset
open scoped Classical
theorem saturated {n : ℕ} [NeZero n] (S : Finset (Fin n → ℂ)) (T : Set (Fin n → ℂ))
    (f : Fin n → ℕ) (pos : ∀ i, 0 < f i) (lo : ∏ i, f i ≤ S.card)
    (sub : (↑S : Set (Fin n → ℂ)) ⊆ T)
    (cap : ∀ i (y : Fin n → ℂ), ∃ r : Finset ℂ, r.card ≤ f i ∧
      ∀ x ∈ T, (∀ j, j < i → x j = y j) → x i ∈ r) :
    (↑S : Set (Fin n → ℂ)) = T ∧ S.card = ∏ i, f i ∧ ∀ i, ∀ y ∈ S,
      ((S.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i)).card = f i := by
  have h (A : Finset (Fin n → ℂ)) (u : (↑A : Set (Fin n → ℂ)) ⊆ T)
      (i : Fin n) (y : Fin n → ℂ) :
      ((A.filter (fun x => ∀ j, j < i → x j = y j)).image (fun x => x i)).card ≤ f i := by
    obtain ⟨r,k,e⟩ := cap i y
    refine le_trans (card_le_card ?_) k
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact e x (u (mem_filter.mp hx).1) (mem_filter.mp hx).2
  have ne := card_pos.mp ((prod_pos (s:=univ) (fun i _ => pos i)).trans_le lo)
  obtain ⟨ub,eq⟩ := satBound S ne f pos (h S sub)
  have e := ub.antisymm lo
  refine ⟨Set.Subset.antisymm sub ?_,e,eq e⟩
  intro x hx
  by_contra q
  have inc : (↑(insert x S) : Set (Fin n → ℂ)) ⊆ T := by
    intro z hz
    rcases mem_insert.mp hz with a|a
    · exact a.symm ▸ hx
    exact sub a
  have r := (satBound (insert x S) (insert_nonempty _ _) f pos (h _ inc)).1
  rw [card_insert_of_notMem (show x ∉ S from q),e] at r
  omega
end Fn119
#print axioms Fn119.saturated
