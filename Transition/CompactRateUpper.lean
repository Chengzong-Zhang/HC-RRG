import Transition.BarrierMix
import Transition.BarrierAdjustment

namespace Transition
open P8Hardcore Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open Classical
attribute [local instance high] Small.stateFintype

theorem compact_rate_deriv (b : ℝ) :
    HasDerivAt (fun t => I (exp t)) (2*h b-1) b := by
  have he (t : ℝ) : I (exp t) = 2*soft t - log 4-t := by
    unfold I soft
    rw [log_div (by positivity) (by positivity),log_pow,log_mul (by norm_num) (exp_pos t).ne',log_exp]
    norm_num <;> ring
  simp_rw [he]
  have hs : HasDerivAt soft (h b) b :=
    ((hasDerivAt_exp b).const_add 1).log (by positivity)
  simpa using (((hs.const_mul 2).sub_const (log 4)).sub (hasDerivAt_id b))

private theorem compact_deriv_integral (L C M b : ℝ) (hb : 0 ≤ b) :
    let F := fun t => M*(L*(2*h t-1)+C)
    IntervalIntegrable F volume 0 b ∧
      (∫ t in (0:ℝ)..b, F t) = M*(L*I (exp b)+C*b) := by
  intro F
  let Φ := fun t => M*(L*I (exp t)+C*t)
  have hv (t : ℝ) : HasDerivAt Φ (F t) t := by
    simpa only [Φ,F,id_eq,mul_one] using
      (((compact_rate_deriv t).const_mul L).add ((hasDerivAt_id t).const_mul C)).const_mul M
  have hc : Continuous F := by
    have hh : Continuous h := continuous_exp.div (continuous_const.add continuous_exp)
      (fun t => by positivity)
    exact continuous_const.mul ((continuous_const.mul ((continuous_const.mul hh).sub
      continuous_const)).add continuous_const)
  refine ⟨hc.intervalIntegrable _ _,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hv t) (hc.intervalIntegrable _ _)]
  simp only [Φ,exp_zero,mul_zero,add_zero]
  have h1 : I 1 = 0 := by norm_num [I]
  simp [h1]

/-- Integrating the compact-activity occupation bound and converting the two
clocks costs only an explicit logarithmic finite-size adjustment. -/
theorem compact_rates_upper_of_deriv {n d : ℕ} [Nonempty (Fin n)] (G : Graph n)
    {z B C : ℝ} (hz : 1 ≤ z) (hB : z ≤ B) (hN : 0 < N n d)
    (h0 : 1/(2*(n:ℝ)^2) ≤ gap G 1)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc 0 (log z) →
      deriv (logInverseBirthGap G) t ≤ N n d * (L d*(2*h t-1)+C*log (L d))) :
    Rates G d (log z) (fun y => y ≤ L d * I z + C*log (L d)*log z +
      (3*log n+log (1+B)+log (4*(B+2)))/N n d) := by
  let b := log z
  have hz₀ := zero_lt_one.trans_le hz
  have hb : 0 ≤ b := log_nonneg hz
  have hbz : exp b = z := exp_log hz₀
  obtain ⟨hi,hF⟩ := lipschitz_ftc (logInverseBirthGap_lipschitz G) hb
  obtain ⟨he,hint⟩ := compact_deriv_integral (L d) (C*log (L d)) (N n d) b hb
  have hcomp := intervalIntegral.integral_mono_ae_restrict hb hi he (by
    filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact ht ht')
  rw [hF,hint,hbz] at hcomp
  have hstart := initial_gap G h0
  have hg : 0 < gap G z := by
    rw [Small.gap_bridge]
    exact gap_positive_general G hz₀
  obtain ⟨t,ht,ht₀,hm⟩ := mixing_from_gap_general G hz
  have hclock : log (clockScale (V := Fin n) b) = log n + log (1+z) := by
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr inferInstance)
    unfold clockScale
    rw [Fintype.card_fin,hbz,log_mul (by positivity) (by positivity)]
  have hgap := inverse_log_identity G b
  rw [hclock,hbz] at hgap
  have hgap' : log (1/gap G z) ≤ N n d * (L d*I z + C*log (L d)*b) + 2*log n + log (1+z) := by
    rw [Real.log_div one_ne_zero hg.ne',Real.log_one]
    linarith only [hgap,hcomp,hstart]
  have hlog₁ := Real.log_le_log (show 0 < 1+z by linarith) (add_le_add_left hB 1)
  have hlog₂ := Real.log_le_log (show 0 < 4*(z+2) by linarith)
    (show 4*(z+2) ≤ 4*(B+2) by linarith)
  have hcost : 0 ≤ log n + log (4*(B+2)) :=
    add_nonneg (log_nonneg (by exact_mod_cast (Fin.pos_iff_nonempty.mpr inferInstance)))
      (log_nonneg (by linarith))
  refine ⟨?_,t,?_,ht₀,?_,?_⟩
  · rwa [hbz]
  · rwa [hbz]
  · apply (div_le_iff₀ hN).mpr
    rw [add_mul, div_mul_cancel₀ _ hN.ne']
    nlinarith only [hm,hgap',hlog₁,hlog₂]
  · rw [hbz]
    apply (div_le_iff₀ hN).mpr
    rw [add_mul, div_mul_cancel₀ _ hN.ne']
    nlinarith only [hgap',hlog₁,hcost]

end
end Transition

#print axioms Transition.compact_rates_upper_of_deriv
