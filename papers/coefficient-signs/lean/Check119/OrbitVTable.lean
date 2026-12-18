import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Max
namespace Orbit119
open Finset
noncomputable section
variable {I R Y : Type} [DecidableEq I] [DecidableEq Y]
def values (s : Finset R) (T : R → I → Y) (A : Finset I) (x : R) (i : I) :=
  (s.filter (fun y => ∀ j ∈ A,T y j = T x j)).image (fun y => T y i)
def width (s : Finset R) (T : R → I → Y) (A : Finset I) (i : I) :=
  s.sup fun x => (values s T A x i).card
omit [DecidableEq I] in
theorem values_mono (s : Finset R) (T : R → I → Y) {A B : Finset I}
    (h : A ⊆ B) (x : R) (i : I) : values s T B x i ⊆ values s T A x i := by
  apply image_mono
  intro y hy
  obtain ⟨m,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨m,fun j hj => e j (h hj)⟩
omit [DecidableEq I] in
theorem width_mono (s : Finset R) (T : R → I → Y) {A B : Finset I}
    (h : A ⊆ B) (i : I) : width s T B i ≤ width s T A i :=
  Finset.sup_le fun x hx => (card_le_card (values_mono s T h x i)).trans
    (le_sup (f:= fun y => (values s T A y i).card) hx)

variable [Fintype I] (w : Finset I → I → ℕ)
def peak : Finset I → List I → ℕ
 | _,[] => 0
 | A,i::l => max (w A i) (peak (insert i A) l)
def greedy : Finset I → List I → Prop
 | _,[] => True
 | A,i::l => i ∉ A ∧ (∀ j ∉ A,w A i ≤ w A j) ∧ greedy (insert i A) l

def smallest (A : Finset I) :=
  if h : (univ \ A).Nonempty then (univ \ A).inf' h (w A) else 0
def bottleneck := (univ : Finset I).powerset.sup (smallest w)

theorem greedy_exists (s : Finset I) :
    ∃ l : List I,l.Nodup ∧ l.toFinset=s ∧ greedy w (univ \ s) l := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨[],by simp [greedy]⟩
    obtain ⟨i,hi,e⟩ := s.exists_min_image (w (univ \ s)) hne
    obtain ⟨l,nd,fs,g⟩ := ih _ (erase_ssubset hi)
    have f : univ \ s.erase i=insert i (univ \ s) := by ext j;simp [or_iff_not_imp_left]
    rw [f] at g
    exact ⟨i::l,List.nodup_cons.mpr ⟨by rw [← List.mem_toFinset,fs];simp,nd⟩,
      by simp [fs,insert_erase hi],by rw [greedy];exact ⟨by simp [hi],fun j hj => e j (by simpa using hj),g⟩⟩

theorem greedy_le (A : Finset I) (l : List I) (g : greedy w A l) :
    peak w A l ≤ bottleneck w := by
  induction l generalizing A with
  | nil => exact zero_le _
  | cons i l ih =>
    rw [greedy] at g
    obtain ⟨hi,e,f⟩ := g
    rw [peak]
    apply max_le _ (ih _ f)
    apply le_trans _ (le_sup (f:=smallest w) (mem_powerset.mpr (subset_univ A)))
    have t : (univ \ A).Nonempty := ⟨i,by simp [hi]⟩
    rw [smallest,dif_pos t]
    exact le_inf' _ _ (fun j hj => e j (mem_sdiff.mp hj).2)

theorem first_outside (anti : ∀ {A B : Finset I},A ⊆ B → ∀ i,w B i ≤ w A i)
    (A B : Finset I) (ab : A ⊆ B) (l : List I) (cover : ∀ j ∉ B,j ∈ l) :
    smallest w B ≤ peak w A l := by
  unfold smallest
  split
  · rename_i hn
    induction l generalizing A with
    | nil =>
      obtain ⟨j,hj⟩ := hn
      exact absurd (cover j (mem_sdiff.mp hj).2) (List.not_mem_nil)
    | cons i l ih =>
      rw [peak]
      by_cases hi : i ∈ B
      · exact le_max_of_le_right (ih _ (insert_subset hi ab) (fun j hj =>
          (List.mem_cons.mp (cover j hj)).resolve_left (by intro e;subst j;contradiction)))
      exact le_max_of_le_left ((inf'_le (w B) (show i ∈ univ \ B by simp [hi])).trans (anti ab i))
  exact zero_le _

def order (l : List I) := l.Nodup ∧ l.toFinset=univ

theorem best (anti : ∀ {A B : Finset I},A ⊆ B → ∀ i,w B i ≤ w A i) :
    IsLeast {n | ∃ l, order l ∧ peak w ∅ l=n} (bottleneck w) ∧
    (∀ l, order l → greedy w ∅ l → peak w ∅ l=bottleneck w) := by
  have lb (l : List I) (p : order l) : bottleneck w ≤ peak w ∅ l := by
    apply Finset.sup_le
    intro B _
    exact first_outside w anti _ B (empty_subset _) l
      (fun j _ => by rw [←List.mem_toFinset,p.2];exact mem_univ _)
  have eq (l : List I) (p : order l) (g : greedy w ∅ l) :=
    le_antisymm (greedy_le w ∅ l g) (lb l p)
  obtain ⟨l,nd,fs,g⟩ := greedy_exists w univ
  rw [sdiff_self] at g
  exact ⟨⟨⟨l,⟨nd,fs⟩,eq _ ⟨nd,fs⟩ g⟩,by rintro _ ⟨u,p,rfl⟩;exact lb u p⟩,eq⟩

theorem minimax (s : Finset R) (T : R → I → Y) :
    IsLeast {n | ∃ l, order l ∧ peak (width s T) ∅ l=n} (bottleneck (width s T)) ∧
    (∀ l, order l → greedy (width s T) ∅ l → peak (width s T) ∅ l=bottleneck (width s T)) :=
  best _ (fun h => width_mono s T h)
end
end Orbit119
#print axioms Orbit119.width_mono
#print axioms Orbit119.greedy_exists
#print axioms Orbit119.minimax
