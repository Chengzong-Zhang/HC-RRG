import Transition.FirstMomentRoot
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

namespace Transition.Relaxed
noncomputable section
open Real Set Filter
variable {p q : ℝ} {d : ℕ}

theorem firstMomentLeading_deriv_at_scale {s : ℝ} (hd : 0 < d) (hs : Scale d s) :
    HasDerivAt (firstMomentLeading d) (-s/2-1) s := by
  have hi := hasDerivAt_id' s
  have ht := (hi.mul ((Real.hasDerivAt_log hs.1.ne').const_sub (1+L d))).sub
    ((hi.pow 2).div_const 2)
  convert ht using 1
  rw [← (scale_eq hd hs.1).mp hs]
  field_simp [hs.1.ne']
  ring

theorem firstMomentRate_deriv (d : ℕ) (hp : 0 < p) (hu : p < 1/2) :
    deriv (firstMomentRate d) p =
      Real.log (1-p) - Real.log p + d*edgeCostDeriv p := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ := (Real.hasDerivAt_mul_log h₁.ne').comp p ((hasDerivAt_id' p).const_sub 1)
  have hd := ((Real.hasDerivAt_mul_log hp.ne').neg.sub h₂).add
    ((edgeCost_deriv hu).const_mul (d:ℝ))
  have ht : HasDerivAt (firstMomentRate d)
      (Real.log (1-p) - Real.log p + d*edgeCostDeriv p) p := by
    convert hd using 1
    · ext x
      simp [firstMomentRate,Function.comp_apply]
    · ring
  exact ht.deriv

theorem firstMomentRate_deriv_anti (d : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q < 1/2) :
    deriv (firstMomentRate d) q < deriv (firstMomentRate d) p := by
  rw [firstMomentRate_deriv d (hp.trans hpq) hq,firstMomentRate_deriv d hp (hpq.trans hq)]
  have hp' : 0 < 1-p := by linarith
  have hq' : 0 < 1-q := by linarith
  have h₂ : 0 < 1-2*p := by linarith
  have h₃ : 0 < 1-2*q := by linarith
  apply add_lt_add_of_lt_of_le (sub_lt_sub (Real.log_lt_log hq' (by linarith))
    (Real.log_lt_log hp hpq))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold edgeCostDeriv
  rw [← Real.log_div h₃.ne' hq'.ne',← Real.log_div h₂.ne' hp'.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hq' hp']
  nlinarith

/-- The endpoint 1/2 is allowed, although the derivative may diverge there. -/
theorem firstMomentRate_root_unique
    (hp : p ∈ Ioc (0:ℝ) (1/2)) (hq : q ∈ Ioc (0:ℝ) (1/2))
    (hep : firstMomentRate d p = 0) (heq : firstMomentRate d q = 0) : p = q := by
  have hr {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2)
      (hea : firstMomentRate d a = 0) (heb : firstMomentRate d b = 0) : False := by
    have hz : firstMomentRate d 0 = 0 := by simp [firstMomentRate,edgeCost]
    obtain ⟨x,hx,h₁⟩ := exists_deriv_eq_zero ha (firstMomentRate_continuous d).continuousOn
      (hz.trans hea.symm)
    obtain ⟨y,hy,h₂⟩ := exists_deriv_eq_zero hab (firstMomentRate_continuous d).continuousOn
      (hea.trans heb.symm)
    exact (firstMomentRate_deriv_anti d hx.1 (hx.2.trans hy.1) (hy.2.trans_le hb)).ne
      (h₂.trans h₁.symm)
  rcases lt_trichotomy p q with h|h|h
  · exact (hr hp.1 h hq.2 hep heq).elim
  · exact h
  exact (hr hq.1 h hp.2 heq hep).elim

theorem firstMomentRoot_unique :
    ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s →
      ∃ p : ℝ, 0 < p ∧ p < 1/2 ∧ firstMomentRate d p = 0 ∧
        s-100*(L d)^2/d ≤ d*p ∧ d*p ≤ s ∧
        ∀ q ∈ Ioc (0:ℝ) (1/2), firstMomentRate d q = 0 → q = p := by
  filter_upwards [firstMomentRoot_proved] with d hd
  intro s hs
  obtain ⟨p,hp,hu,he,hl,hh⟩ := hd s hs
  exact ⟨p,hp,hu,he,hl,hh,fun _ hq hq' => firstMomentRate_root_unique hq ⟨hp,hu.le⟩ hq' he⟩

end
end Transition.Relaxed
#print axioms Transition.Relaxed.firstMomentLeading_deriv_at_scale
#print axioms Transition.Relaxed.firstMomentRoot_unique

