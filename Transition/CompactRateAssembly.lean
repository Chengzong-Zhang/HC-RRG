import Transition.CompactRateDerivative
import Transition.CompactRateLower
import Transition.BarrierShortLower
import Transition.Threshold
import Transition.FixedStartSmall

namespace Transition
open Classical P8Hardcore Finset Filter Real Relaxed
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 3000000

def BaseGapAtOne : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun n G => 1/(2*(n:ℝ)^2) ≤ gap G 1)

theorem base_gap_of_theorem12 (h : Theorem12) : BaseGapAtOne := by
  filter_upwards [h.1,h.2,fast_window_contains_one] with d ht hw hb
  obtain ⟨s,hs,_⟩ := ht.1
  obtain ⟨b,hb₁,_⟩ := ht.2 s hs
  obtain ⟨a,A,ha,_,hG⟩ := hw
  refine whp_upgrade hG ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(2*a)))] with n hn hna G hg
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hgap := ((hg s b hs hb₁) 0 (by linarith only [hb s b hs hb₁])).2.1
  rw [exp_zero] at hgap
  refine le_trans ?_ hgap
  rw [show 1/(2*(n:ℝ)^2) = (1/(2*(n:ℝ)))/(n:ℝ) by rw [div_div]; congr 1; ring]
  apply div_le_div_of_nonneg_right _ hn₀.le
  exact (div_le_iff₀ (mul_pos (by norm_num) hn₀)).mpr (by
    have := (div_le_iff₀ (by positivity : 0 < 2*a)).mp hna
    nlinarith only [this])

private theorem compact_time_adjustment (d : ℕ) (B : ℝ) :
    Tendsto (fun n : ℕ => (3*log n+log (1+B)+log (4*(B+2)))/N n d) atTop (𝓝 0) := by
  have hl := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hi := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have h := ((hl.const_mul 3).add (hi.const_mul (log (1+B)+log (4*(B+2))))).const_mul (d:ℝ)
  simp only [mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  change (d:ℝ)*(3*(log (n:ℝ)/n)+(log (1+B)+log (4*(B+2)))*(n:ℝ)⁻¹) = _
  unfold N
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  ring

theorem theorem201_of_base_and_derivative (hbase : BaseGapAtOne)
    (hder : ∀ B : ℝ, 1 < B → ∀ᶠ d : ℕ in atTop,
      WithHighProbabilityDegree d (CompactDerivativeEvent d B)) : Theorem201 := by
  constructor
  · intro B hB
    obtain ⟨C,hC,hC'⟩ := compact_rate_lower_proved B hB
    let K := max C 53
    refine ⟨K,by unfold K; linarith [le_max_right C (53:ℝ)],?_⟩
    filter_upwards [hbase,hder B hB,hC',large_degree] with d hb hδ hG hd
    have hL : 1 ≤ L d := by linarith only [hd.2]
    refine whp_upgrade (whp_and hb (whp_and hδ hG)) ?_
    filter_upwards [eventually_ge_atTop 1,
      (compact_time_adjustment d B).eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1))]
      with n hn he G hG z hz hBz
    letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hN : 0 < N n d := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd.1)
    have hr := rates_intersection (hG.2.2 z hz hBz)
      (compact_rates_of_band_and_base G hz hBz hN hG.1 hG.2.1)
    have hzℓ : 0 ≤ log z*log (L d) := mul_nonneg (log_nonneg hz) (log_nonneg hL)
    apply rates_mono hr
    intro t ht
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [ht.1,mul_le_mul_of_nonneg_right (le_max_left C (53:ℝ)) (by linarith : 0 ≤ 1+log z*log (L d))]
    · have hK : 53 ≤ K := le_max_right C _
      nlinarith only [ht.2,he,hzℓ,
        mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ 1+log z*log (L d))]
  · intro z hz r hr hri
    exact fixed_max_start_proved z hz r hr hri

theorem theorem201_of_theorem12 (h : Theorem12) : Theorem201 :=
  theorem201_of_base_and_derivative (base_gap_of_theorem12 h)
    (fun B hB => compact_derivative_whp B hB.le)

end
end Transition

#print axioms Transition.base_gap_of_theorem12
#print axioms Transition.theorem201_of_base_and_derivative
#print axioms Transition.theorem201_of_theorem12
