import Transition.ExitTV

namespace Transition.ExitPath
open P8Hardcore Finset
noncomputable section
open Classical
variable {A : Type} [Fintype A] {μ : A → ℝ} {P : A → A → ℝ} {E D : A → Prop}

def flag (E : A → Prop) (x : A) : ℝ := if E x then 1 else 0

theorem flag_bool (E : A → Prop) (x : A) : flag E x = 0 ∨ flag E x = 1 := by
  unfold flag
  split <;> simp

theorem mean_flag (μ : A → ℝ) (E : A → Prop) : mean μ (flag E) = mass μ E := by
  simp [mean,flag,mass,mul_ite]

theorem exit_flag (hk : IsKernel P) (hμ : IsProbability μ) (hb : Boundary P E D) :
    Exit μ P (flag E) 1 ≤ mass μ D := by
  rw [Exit,Function.iterate_one,mean,mass]
  refine sum_le_sum fun x _ => ?_
  have hx : 0 ≤ step P (flag E) x :=
    sum_nonneg fun y _ => mul_nonneg (hk.1 x y) (by unfold flag; split <;> simp)
  by_cases he : E x
  · rw [show flag E x = 1 by simp [flag,he], one_mul]
    by_cases hd : D x
    · rw [if_pos hd]
      exact mul_le_of_le_one_right (hμ.1 x) (sub_le_self _ hx)
    have hstep : step P (flag E) x = 1 := by
      refine Eq.trans ?_ (hk.2 x)
      refine sum_congr rfl fun y _ => ?_
      rcases (hk.1 x y).eq_or_lt with h|h
      · rw [← h,zero_mul]
      have hy : E y := by_contra fun h' => hd (hb x y he h' h)
      simp [flag,hy]
    simp [hstep,hd]
  · rw [show flag E x = 0 by simp [flag,he],zero_mul,mul_zero]
    split
    · exact hμ.1 x
    · exact le_rfl

theorem some_le_mean (hμ : IsProbability μ) (f : A → ℝ) :
    ∃ x, 0 < μ x ∧ f x ≤ mean μ f := by
  have hs : ∃ x, 0 < μ x := by
    by_contra! h
    have h0 := sum_nonpos (s:=univ) (fun i _ => h i)
    rw [hμ.2] at h0
    norm_num at h0
  obtain ⟨x,hx⟩ := hs
  by_contra! h
  have hh : (∑ y, μ y * mean μ f) < ∑ y, μ y * f y := by
    refine sum_lt_sum ?_ ⟨x,mem_univ _,mul_lt_mul_of_pos_left (h x hx) hx⟩
    intro y _
    rcases (hμ.1 y).eq_or_lt with hy|hy
    · rw [← hy,zero_mul,zero_mul]
    exact (mul_lt_mul_of_pos_left (h y hy) hy).le
  rw [← sum_mul,hμ.2,one_mul] at hh
  exact lt_irrefl (mean μ f) hh

theorem worst_of_boundary (hk : IsKernel P) (hμ : IsProbability μ) (hs : evolve P μ = μ)
    (hb : Boundary P E D) (he : 0 < mass μ E) (t : ℕ) :
    ∃ x, E x ∧ 1 - mass μ E - t * mass μ D / mass μ E ≤
      totalVariation ((evolve P)^[t] (pointMass x)) μ := by
  obtain ⟨x,hx,h⟩ := some_le_mean (given_law hμ he) (leave P E t)
  refine ⟨x,given_pos hx,le_trans ?_ (tv_lower hk hμ E t x)⟩
  exact sub_le_sub_left (h.trans (conditioned_union hk hμ hs hb (fun _ a => a) he t)) _
end
end Transition.ExitPath
