import Check119.PathFiber
namespace Path119
open Finset Polynomial
open scoped Classical
variable {n : ℕ} {I : Type} [Fintype I]

def Records (τ : Equiv.Perm (Fin n)) (E T : I → Fin n → ℕ) :=
  ∃ uses : I → Fin (2^n) → Prop, (∀ b, ∃ r, uses r b) ∧
  ∀ i (a : Fin (2^n)) r, ∃ p : Polynomial ℂ, ∀ b : Fin (2^n),
    uses r b → Prefix τ i.val a.val b.val →
    p ≠ 0 ∧ p.natDegree ≤ E r i ∧ p.support.card ≤ T r i ∧
    p.eval (value b.val ((τ i).val+1):ℂ) = 0

theorem P2 (τ : Equiv.Perm (Fin n)) (E T : I → Fin n → ℕ) (h : Records τ E T)
    (i : Fin n) : 2^jump τ i ≤ ∑ r,E r i ∧ 2^jump τ i ≤ ∑ r,(T r i-1) := by
  obtain ⟨u,cover,f⟩ := h
  let a : Fin (2^n) := ⟨0,by positivity⟩
  choose p hp using f i a
  let s := fiber (depth τ i.val) ((τ i).val+1) a.val
  obtain ⟨card,pos,iff'⟩ := P1 τ i a
  let t := fun r => s.filter fun z => ∃ b : Fin (2^n),
    u r b ∧ Prefix τ i.val a.val b.val ∧ value b.val ((τ i).val+1) = z
  have low : 2^jump τ i ≤ ∑ r,(t r).card := by
    rw [←card]
    refine le_trans (card_le_card (t:=univ.biUnion t) ?_) card_biUnion_le
    intro z hz
    obtain ⟨b,hb,e⟩ := (iff' z).mp hz
    obtain ⟨r,hr⟩ := cover b
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨hz,b,hr,hb,e⟩⟩
  have l (r) : (t r).card ≤ E r i ∧ (t r).card ≤ T r i - 1 := by
    rcases (t r).eq_empty_or_nonempty with z|⟨x,hx⟩
    · simp [z]
    obtain ⟨b,v,e,_⟩ := (mem_filter.mp hx).2
    obtain ⟨nz,d,w,_⟩ := hp r b v e
    have k := Cycle119.sparse (p r) nz (t r) (fun x m => pos x (mem_filter.mp m).1) (by
      intro y hy
      obtain ⟨c,m,q,rfl⟩ := (mem_filter.mp hy).2
      exact (hp r c m q).2.2.2)
    have := Cycle119.terms_le (p r)
    omega
  exact ⟨low.trans (sum_le_sum (fun r _ => (l r).1)), low.trans (sum_le_sum (fun r _ => (l r).2))⟩

theorem lower [NeZero n] (τ : Equiv.Perm (Fin n)) (E T : I → Fin n → ℕ) (h : Records τ E T) :
    L τ ≤ ∑ r,∑ i,E r i ∧ C τ ≤ univ.sup (fun i => ∑ r,E r i) ∧
    C τ ≤ ∑ r, univ.sup (E r) ∧ n + L τ ≤ ∑ r,∑ i,T r i := by
  have l := P2 τ E T h
  obtain ⟨i,hi,e⟩ := sup_mem_of_nonempty (f:=jump τ) univ_nonempty
  have c : C τ ≤ ∑ r,E r i := by rw [C,height,← e];exact (l i).1
  refine ⟨by rw [sum_comm (s:=univ) (t:=univ) (f:=E)];exact sum_le_sum (fun k _ => (l k).1),
    c.trans (le_sup (f:=fun i => ∑ r,E r i) hi),
    c.trans (sum_le_sum (fun r _ => le_sup hi)),?_⟩
  have q : ∑ _ : Fin n, (1:ℕ) = n := by simp
  rw [sum_comm (f:=T),L];conv_lhs => lhs;rw [←q]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro k _
  have low := (l k).2
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt (lt_of_lt_of_le (by positivity) low))
  rw [←add_sum_erase _ _ (mem_univ r)] at low ⊢
  have le := sum_le_sum (s:=univ.erase r) (fun j _ => Nat.sub_le (T j k) 1)
  omega
end Path119
#print axioms Path119.P2
#print axioms Path119.lower
