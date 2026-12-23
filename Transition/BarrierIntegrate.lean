import Transition.BarrierDensity
import Transition.BarrierFTC
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology NNReal

variable {d : ℕ} {s b B u a δ M t : ℝ} {K : ℝ≥0} {F : ℝ → ℝ}

theorem integralWidth_eq (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (ht : t ∈ Icc (0:ℝ) 0.1) {l r : ℝ} (hr : ValleyRoots d s t l r) :
    integralWidth d s t = Real.log (r/l) :=
  (integrated_speed hd hl hs ht).1.unique (barrier_width hr)

theorem width_nonneg (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (ht : t ∈ Icc (0:ℝ) 0.1) : 0 ≤ integralWidth d s t := by
  unfold integralWidth
  apply intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 0.09)
  intro x hx
  unfold barrierSpeed
  split
  · have he := logisticD_lower (x := t-x) (by linarith [ht.1,hx.2]) (by linarith [ht.2,hx.1])
    unfold slopeB
    linarith [mul_le_mul_of_nonneg_left he hs.1.le,(scale_sandwich hd hl hs).1]
  · exact le_rfl

theorem integrate_width (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hu : 0 ≤ u+δ) (hub : u ≤ b) (hb : b+δ ≤ 0.1) (M : ℝ) :
    let W := fun x => M*(integralWidth d s (x+δ) + 3*δ)
    IntervalIntegrable W volume u b ∧
    (∫ x in u..b, W x) = M*(barrier d s (b+δ) - barrier d s (u+δ) + 3*δ*(b-u)) := by
  have h (x : ℝ) (hx : x ∈ Icc u b) :=
    integrated_speed hd hl hs (b := x+δ) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hi : IntervalIntegrable (fun x => integralWidth d s (x+δ)) volume u b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hub
    intro x hx
    have h' : ContinuousAt (fun y : ℝ => y+δ) x := continuousAt_id.add continuousAt_const
    exact ((h x hx).2.tendsto.comp h').mono_left nhdsWithin_le_nhds
  have hf : ∀ x ∈ uIcc u b,
      HasDerivAt (fun y => barrier d s (y+δ)) (integralWidth d s (x+δ)) x := by
    rw [uIcc_of_le hub]
    intro x hx
    simpa only [Function.comp_def,mul_one] using
      (h x hx).1.comp x ((hasDerivAt_id' x).add_const δ)
  exact ⟨(hi.add intervalIntegrable_const).const_mul M,by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi,intervalIntegral.integral_const,smul_eq_mul]
    ring⟩

theorem plateau_bound (hf : LipschitzWith K F) (ht : 0 ≤ t) (ha : F 0 ≤ a)
    (he : ∀ᵐ x : ℝ, x ∈ Ioc 0 t → F x ≤ a) : max (F t) a ≤ a := by
  have hq := (lipschitz_ftc (hf.max_const a) ht).2
  have hz : (∫ x in (0:ℝ)..t, deriv (fun y => max (F y) a) x) = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (truncation_ae hf a),ae_restrict_of_ae he,
      ae_restrict_mem measurableSet_Ioc] with x h1 h2 hx
    rw [h1,if_neg (not_lt_of_ge (h2 hx))]
    rfl
  rw [hz,max_eq_right ha] at hq
  linarith

/-- Integrate a bound valid only on the active set of the Lipschitz
envelope. The derivative is not required to have either sign. -/
theorem integrate_active (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ B)
    (hb : 0 ≤ b) (ht : b+δ ≤ 0.1) (hM : 0 ≤ M) (hf : LipschitzWith K F) (ha : F 0 ≤ a)
    (he : ∀ᵐ x : ℝ, x ∈ Ioc 0 b → a < F x → B < x+δ ∧
      deriv F x ≤ M*(integralWidth d s (x+δ) + 3*δ)) :
    max (F b) a - a ≤ M*(barrier d s (b+δ) + 3*δ*max (b-B+δ) 0) := by
  have hh (t : ℝ) (hp : 0 ≤ t) (hu : t ≤ b) (hw : t ≤ B-δ) : max (F t) a ≤ a := by
    apply plateau_bound hf hp ha
    filter_upwards [he] with x hx h
    exact le_of_not_gt fun H => by linarith [(hx ⟨h.1,h.2.trans hu⟩ H).1,h.2]
  rcases le_total b (B-δ) with h|h
  · exact (sub_nonpos.mpr (hh b hb le_rfl h)).trans (mul_nonneg hM
      (add_nonneg (barrier_nonneg _ _ _) (mul_nonneg (by positivity) (le_max_right _ _))))
  have h0 := sub_nonneg.mpr hδ'
  have hlower := hh _ h0 h le_rfl
  obtain ⟨hi,hq⟩ := lipschitz_ftc (hf.max_const a) h
  obtain ⟨hj,hr⟩ := integrate_width hd hl hs (by linarith) h ht M
  have hw := intervalIntegral.integral_mono_ae_restrict h hi hj (by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae (truncation_ae hf a),
      ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])]
      with x hx hx' hxb hx0
    rw [hx']
    split
    · next hpos =>
        exact (hx ⟨lt_of_le_of_ne (h0.trans hxb.1) hx0.symm,hxb.2⟩ hpos).2
    · exact mul_nonneg hM (add_nonneg (width_nonneg hd hl hs
        ⟨by linarith [hxb.1],by linarith [hxb.2]⟩) (by positivity)))
  rw [hq,hr] at hw
  rw [max_eq_left (by linarith : 0 ≤ b-B+δ)]
  linarith only [hw,hlower,mul_nonneg hM (barrier_nonneg d s (B-δ+δ))]

end
end Transition
#print axioms Transition.integrate_active

