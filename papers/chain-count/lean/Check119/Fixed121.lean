import Check119.Switch121

namespace Fixed121
open Switch121
noncomputable section

def eqs (p n x y : ℂ) : Prop := x*(x-1)=2*p*y ∧ y*(y-1)=2*n*x
def fork (p n x y j : ℂ) : Prop := x*(x-1)=2*j*p ∧ y=j+(2*j-1)*n*x

lemma root (y : ℂ) (h : y*(y-1)=0) : y=0 ∨ y=1 := by
  simpa [sub_eq_zero] using (mul_eq_zero.mp h)

lemma rare (y : ℂ) (h : y*(y-1)=2) : y= -1 ∨ y=2 := by
  have a : (y+1)*(y-2)=0 := by linear_combination h
  rcases mul_eq_zero.mp a with e|e
  · left; linear_combination e
  · right; linear_combination e

lemma normal (p x y : ℂ) :
    eqs p 0 x y ↔ fork p 0 x y 0 ∨ fork p 0 x y 1 := by
  constructor
  · rintro ⟨hx,hy⟩
    simp only [mul_zero,zero_mul] at hy
    rcases root _ hy with rfl|rfl
    · left; unfold fork; simp_all [mul_zero]
    · right; unfold fork; simp_all
  · rintro (⟨h,r⟩|⟨h,r⟩) <;> rw [r] <;> unfold eqs <;> simp_all

theorem two (p n x y : ℂ) (leg : outputs p n) :
    eqs p n x y ↔ fork p n x y 0 ∨ fork p n x y 1 := by
  rcases leg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact normal _ _ _
  · exact normal _ _ _
  constructor
  · rintro ⟨a,b⟩
    simp only [mul_zero,zero_mul] at a
    rcases root _ a with rfl|rfl
    · simp only [mul_zero] at b
      rcases root _ b with rfl|rfl <;> norm_num [fork]
    · simp only [mul_one] at b
      rcases rare _ b with rfl|rfl <;> norm_num [fork]
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩) <;> simp only [mul_zero] at a <;>
      rcases root _ a with rfl|rfl <;> norm_num [eqs]

theorem disjoint (p n x y : ℂ) (leg : outputs p n)
    (a : fork p n x y 0) (b : fork p n x y 1) : False := by
  obtain ⟨q,r⟩ := a
  obtain ⟨_,t⟩ := b
  simp only [mul_zero,zero_mul] at q
  rcases root _ q with rfl|rfl <;>
    rcases leg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num at r t <;> rw [r] at t <;> norm_num at t

theorem four : ∀ x : ℂ, (∃ y, eqs 1 0 x y) ↔ x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 2 := by
  intro x
  constructor
  · rintro ⟨y,h,k⟩
    simp only [mul_zero,zero_mul] at k
    rcases root _ k with rfl|rfl
    · simp only [mul_zero] at h
      exact (root x h).imp_right Or.inl
    · simp only [mul_one] at h
      exact Or.inr (Or.inr (rare x h))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by norm_num [eqs]⟩
    · exact ⟨0,by norm_num [eqs]⟩
    · exact ⟨1,by norm_num [eqs]⟩
    · exact ⟨1,by norm_num [eqs]⟩

theorem late (y : ℂ) :
    (∃ n : ℂ, (n=0 ∨ n=1) ∧ eqs 0 n 1 y) ↔ y=0 ∨ y=1 ∨ y= -1 ∨ y=2 := by
  constructor
  · rintro ⟨n,rfl|rfl,_,h⟩
    · simp only [mul_zero,mul_one] at h
      exact (root y h).imp_right Or.inl
    · simp only [mul_one] at h
      exact Or.inr (Or.inr (rare _ h))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,Or.inl rfl,by norm_num [eqs]⟩
    · exact ⟨0,Or.inl rfl,by norm_num [eqs]⟩
    · exact ⟨1,Or.inr rfl,by norm_num [eqs]⟩
    · exact ⟨1,Or.inr rfl,by norm_num [eqs]⟩

theorem bias (m r : ℕ) (pos : 0<m) (cnt : 8*r≤m) (same : m=4*r) : False := by omega

end
end Fixed121
