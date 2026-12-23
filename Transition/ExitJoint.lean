import Transition.ExitPath
namespace Transition.ExitPath
open P8Hardcore Finset
noncomputable section
open Classical
variable {A B : Type*} [Fintype A] [Fintype B]
variable {P : A → A → ℝ} {Q : B → B → ℝ} {K : A × B → A × B → ℝ}

/-- Marginal identities on the full path space, not just at the last time. -/
def PathCoupling (P : A → A → ℝ) (Q : B → B → ℝ) (K : A × B → A × B → ℝ) :=
  IsKernel K ∧ ∀ t (x : A) (y : B),
    (∀ F, pay K t (x,y) (fun w => F (Prod.fst ∘ w)) = pay P t x F) ∧
    (∀ H, pay K t (x,y) (fun w => H (Prod.snd ∘ w)) = pay Q t y H)

theorem compare (hk : PathCoupling P Q K) (R : A × B → Prop)
    (hr : ∀ x y, R x → 0 < K x y → R y)
    {U : A → Prop} {E : B → Prop}
    (he : ∀ z, R z → E z.2 → U z.1) (n : ℕ) (x : A) (y : B) (hxy : R (x,y)) :
    leave P U n x ≤ leave Q E n y := by
  unfold leave
  rw [← (hk.2 n x y).1,← (hk.2 n x y).2]
  refine pay_le hk.1 R hr n (x,y) hxy _ _ ?_
  intro w hw
  simp only [Function.comp_apply]
  split
  · next h =>
    obtain ⟨i,hi⟩ := h
    have h' : ∃ j, ¬ E (w j).2 := ⟨i,fun hj => hi (he _ (hw i) hj)⟩
    rw [if_pos h']
  · split <;> norm_num

theorem compare_start (hk : PathCoupling P Q K) (R : A × B → Prop)
    (hr : ∀ x y, R x → 0 < K x y → R y) {U : A → Prop} {E : B → Prop}
    (he : ∀ z, R z → E z.2 → U z.1) (n : ℕ) (x : A) {ν : B → ℝ}
    (hν : IsProbability ν) (hxy : ∀ y, 0 < ν y → R (x,y)) :
    leave P U n x ≤ mean ν (leave Q E n) := by
  calc
    _ = (∑ y, ν y) * leave P U n x := by rw [hν.2,one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun y _ => ?_
      rcases (hν.1 y).eq_or_lt with hy|hy
      · rw [← hy,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (compare hk R hr he n x y (hxy y hy)) hy.le
end
end Transition.ExitPath
