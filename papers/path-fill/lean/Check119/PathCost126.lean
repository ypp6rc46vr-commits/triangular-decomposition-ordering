import Check119.OneFill126
namespace PathCost126
open Finset

def next (d : ℕ) (f : ℕ → ℝ) (t : ℕ) :=
  if t < d then (t:ℝ)+1 else ∑ i ∈ range d, f (t-i)

def F : List ℕ → ℕ → ℝ
  | [] => fun _ => 1
  | d::ds => next d (F ds)

theorem order (d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) (hf : ∀ t, 1 ≤ f t)
    (hm : Monotone f) : (∀ t, 1 ≤ next d f t) ∧ Monotone (next d f) := by
  have aux (t : ℕ) : (d:ℝ) ≤ ∑ i ∈ range d, f (t-i) := by
    simpa using sum_le_sum (s:=range d) (fun i _ => hf (t-i))
  constructor
  · intro t
    unfold next
    split
    · simp
    exact le_trans (by exact_mod_cast hd : (1:ℝ) ≤ d) (aux t)
  intro s t hst
  unfold next
  split_ifs with h k k
  · gcongr
  · exact le_trans (by exact_mod_cast h : (s:ℝ)+1 ≤ d) (aux t)
  · omega
  · exact sum_le_sum fun i _ => hm (Nat.sub_le_sub_right hst _)

theorem monotone (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    (∀ t, 1 ≤ F ds t) ∧ Monotone (F ds) := by
  induction ds with
  | nil => exact ⟨fun _ => le_rfl,monotone_const⟩
  | cons d ds ih =>
    have z := ih (by simp_all)
    exact order d (h d (by simp)) _ z.1 z.2

-- Stop only at a genuine leaf or whenever a degree is below its current modulus.
inductive Cost : List ℕ → ℕ → ℝ → Prop where
  | stop {d ds t c} (term : ds = [] ∨ t < d)
      (hl : F (d::ds) t ≤ 2*c) (hu : c ≤ F (d::ds) t) : Cost (d::ds) t c
  | split {d ds t} (h : d ≤ t) (c : ℕ → ℝ)
      (sub : ∀ i ∈ range d, Cost ds (t-i) (c i)) : Cost (d::ds) t (∑ i ∈ range d, c i)

theorem once {ds : List ℕ} {t : ℕ} {c : ℝ} (h : Cost ds t c) :
    F ds t ≤ 2*c ∧ c ≤ F ds t := by
  induction h with
  | stop _ hl hu => exact ⟨hl,hu⟩
  | split h c _ ih =>
    rw [F,next,if_neg (not_lt.mpr h),Finset.mul_sum]
    exact ⟨sum_le_sum fun i hi => (ih i hi).1,sum_le_sum fun i hi => (ih i hi).2⟩

theorem leaf {d c : ℕ} (h : 1 + 2*c ≥ d) (hd : Even d) : d ≤ 2*c := by
  obtain ⟨k,hk⟩ := hd
  omega

theorem approx {a : ℝ} (ha : 1 ≤ a) (f g : ℕ → ℝ)
    (hl : ∀ t, g t ≤ f t) (hu : ∀ t, f t ≤ a*g t) (d t : ℕ) :
    next d g t ≤ next d f t ∧ next d f t ≤ a * next d g t := by
  unfold next
  split
  · exact ⟨le_rfl,le_mul_of_one_le_left (by positivity) ha⟩
  rw [mul_sum]
  exact ⟨sum_le_sum fun i _ => hl _,sum_le_sum fun i _ => hu _⟩

def G (round : ℝ → ℝ) : List ℕ → ℕ → ℝ
  | [] => fun _ => 1
  | d::ds => fun t => round (next d (G round ds) t)

theorem compress {q : ℝ} (hq : 1 ≤ q) (round : ℝ → ℝ)
    (hr : ∀ x, 0 ≤ x → round x ≤ x ∧ x ≤ q * round x)
    (ds : List ℕ) (t : ℕ) :
    0 ≤ G round ds t ∧ G round ds t ≤ F ds t ∧ F ds t ≤ q^ds.length*G round ds t := by
  have hp : 0 < q := by linarith
  induction ds generalizing t with
  | nil => simp [F,G]
  | cons d ds ih =>
    have h := approx (one_le_pow₀ hq (n:=ds.length)) (F ds) (G round ds)
      (fun s => (ih s).2.1) (fun s => (ih s).2.2) d t
    have hn : 0 ≤ next d (G round ds) t := by
      unfold next
      split
      · positivity
      exact sum_nonneg fun i _ => (ih _).1
    have hh := hr _ hn
    rw [G,F,List.length_cons,pow_succ, mul_assoc]
    exact ⟨nonneg_of_mul_nonneg_right (hn.trans hh.2) hp,hh.1.trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_left hh.2 (by positivity))⟩

theorem select {x y a b e : ℝ} (he : 0 ≤ e) (h : a ≤ b)
    (hx : x ≤ (1+e)*a) (hy : b/2 ≤ y) : x ≤ 2*(1+e)*y := by
  have : a ≤ 2*y := by linarith
  linarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1+e)]
end PathCost126
