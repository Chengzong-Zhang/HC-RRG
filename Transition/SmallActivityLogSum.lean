import Transition.SmallActivityBlock
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {S : Type} [Fintype S] {μ f g : S → ℝ}

def discrepancy (a b : ℝ) := a * (log a - log b)

theorem tangent_bound {a b m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b)
    (hm : 0 < m) (hn : 0 < n) :
    a*(log m - log n)+a - b*(m/n) ≤ discrepancy a b := by
  rcases ha.eq_or_lt with rfl|ha
  · simp only [discrepancy,zero_mul,add_zero]
    exact sub_le_self _ (by positivity)
  have hb' := hab ha
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hab ha) (div_pos hm hn)) ha)
  rw [log_div (by positivity) ha.ne',log_mul (hab ha).ne' (by positivity),log_div hm.ne' hn.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul (_ / a),div_mul_cancel₀ _ ha.ne'] at hh
  unfold discrepancy
  linarith only [hh]

theorem log_sum (hp : IsProbability μ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfg : ∀ x, 0 < f x → 0 < g x) :
    discrepancy (mean μ f) (mean μ g) ≤ mean μ (fun x => discrepancy (f x) (g x)) := by
  have hm : 0 ≤ mean μ f := sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hf x)
  rcases hm.eq_or_lt with hm|hm
  · rw [← hm,discrepancy,zero_mul]
    have he (x) : μ x * f x = 0 := le_antisymm
      ((single_le_sum (f:=fun y => μ y * f y) (fun y _ => mul_nonneg (hp.1 y) (hf y))
        (mem_univ x)).trans_eq hm.symm) (mul_nonneg (hp.1 x) (hf x))
    simp only [mean,discrepancy,← mul_assoc,he,zero_mul,sum_const_zero,le_refl]
  have hn : 0 < mean μ g := by
    by_contra! h
    apply hm.not_le
    refine sum_nonpos fun x _ => ?_
    rcases (hp.1 x).eq_or_lt with hx|hx
    · rw [← hx,zero_mul]
    rcases (hf x).eq_or_lt with hfx|hfx
    · rw [← hfx,mul_zero]
    exact False.elim ((mul_pos hx (hfg x hfx)).not_le
      ((single_le_sum (f:=fun y => μ y * g y) (fun y _ => mul_nonneg (hp.1 y) (hg y))
        (mem_univ x)).trans h))
  have hs := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (tangent_bound (hf x) (hg x) (hfg x) hm hn) (hp.1 x)
  simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,← sum_mul] at hs
  change mean μ f * log (mean μ f) - mean μ f * log (mean μ g) + mean μ f -
    mean μ g * (mean μ f / mean μ g) ≤ _ at hs
  rw [mul_div_cancel₀ _ hn.ne',add_sub_cancel_right,← mul_sub] at hs
  exact hs

variable {n : ℕ} (G : Graph n) (p : State G → ℝ) (A : Finset (Fin n))

theorem step_positive (hp : ∀ Y, 0 < p Y) (g : State G → ℝ)
    (hg : ∀ Y, 0 ≤ g Y) (X : State G) (hx : 0 < g X) : 0 < step (fiberK G p A) g X := by
  have he : 0 < fiberK G p A X X := by
    have hmem : X ∈ extFiber G A X := by simp [extFiber]
    rw [fiberK,if_pos hmem]
    exact div_pos (hp X) ((hp X).trans_le (single_le_sum (f:=p) (fun Y _ => (hp Y).le) hmem))
  exact (mul_pos he hx).trans_le (single_le_sum (f:=fun Y => fiberK G p A X Y * g Y)
    (fun Y _ => mul_nonneg ((fiber_kernel G p A hp).1 X Y) (hg Y)) (mem_univ X))

theorem fiber_log (hp : ∀ Y, 0 < p Y) (g : State G → ℝ) :
    let h := step (fiberK G p A) g
    phiEnt p g - phiEnt p h = mean p (fun Y => discrepancy (g Y) (h Y)) := by
  let K := fiberK G p A
  let h := step K g
  have hs := mean_step (fiber_kernel G p A hp) (fiber_reversible G p A) g
  have he : step K (fun Y => g Y * log (h Y)) = fun Y => h Y * log (h Y) := by
    funext X
    conv_rhs => lhs; unfold h step
    rw [step,sum_mul]
    apply sum_congr rfl
    intro Y _
    by_cases hy : Y ∈ extFiber G A X
    · have eq : h Y = h X := by
        simp only [h,K,step,fiberK,extFiber,(mem_filter.mp hy).2]
      rw [eq,mul_assoc]
    · have h0 : K X Y = 0 := if_neg hy
      rw [h0,zero_mul,zero_mul,zero_mul]
  have hr := mean_step (fiber_kernel G p A hp) (fiber_reversible G p A)
    (fun Y => g Y * log (h Y))
  change mean p (step K _) = _ at hr
  rw [he] at hr
  change phiEnt p g - phiEnt p h = mean p _
  change mean p h = mean p g at hs
  rw [phiEnt,phiEnt,hs,hr,sub_sub_sub_cancel_right]
  simp only [mean,discrepancy,mul_sub,sum_sub_distrib]
  rfl

end
end Transition.Local
#print axioms Transition.Local.log_sum
