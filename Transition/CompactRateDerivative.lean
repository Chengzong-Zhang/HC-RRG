import Transition.EmpiricalTiltBandWhp
import Transition.RayleighTiltDerivative
import Transition.CompactRateUpper

namespace Transition
open Classical P8Hardcore Finset Filter Set Real MeasureTheory Local Empirical Band
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 3500000

def CompactDerivativeEvent (d : ℕ) (B : ℝ) (n : ℕ) (G : Graph n) : Prop :=
  ∀ hn : Nonempty (Fin n), letI := hn
    ∀ᵐ b : ℝ, 1 ≤ exp b → exp b ≤ B →
      deriv (logInverseBirthGap G) b ≤ N n d * (L d*(2*Transition.h b-1)+52*log (L d))

private theorem scaled_mean_occupation {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (G : Graph n) (w : State G → ℝ) :
    mean w (fun X => (d:ℝ)*(X.val.card/(n:ℝ))) = mean w (stateSize G) / N n d := by
  unfold mean N
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro X _
  simp only [stateSize]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', Nat.cast_ne_zero.mpr hd.ne'] <;> ring

theorem compact_derivative_of_band {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hL : 100 ≤ L d) {B : ℝ} (hB : 1 ≤ B) (G : Graph n) (hdeg : DegreeLE G d)
    (hband : OccupationBandEvent d B (1+B+B*(2*(d:ℝ)+1)) (log (L d)) n G) :
    CompactDerivativeEvent d B n G := by
  intro hne
  letI := hne
  have hNd : 0 < N n d := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have hℓ : 0 ≤ log (L d) := log_nonneg (by linarith)
  filter_upwards [logInverseBirthGap_ae_square_tilts G hdeg] with b hb
  intro hz hzB
  obtain ⟨f,g,hf,hg,hfD,hgD,hder⟩ := hb
  let z := exp b
  let μ := law G z
  let ρ := fun X => μ X*(f X)^2
  let σ := fun X => μ X*(g X)^2
  have hh : 0 ≤ B*(2*(d:ℝ)+1) := by positivity
  have he₁ : birthEnergy G (fun _ => z) f ≤ 1+B+B*(2*(d:ℝ)+1) := by linarith
  have he₂ : birthEnergy G (fun _ => z) g ≤ 1+B+B*(2*(d:ℝ)+1) := by
    have h := mul_le_mul_of_nonneg_right hzB (by positivity : 0 ≤ 2*(d:ℝ)+1)
    linarith only [hgD,h,hB]
  have hρ := (hband z hz hzB f hf he₁).2
  have hσ := (hband z hz hzB g hg he₂).1
  change mean ρ (fun X => (d:ℝ)*(X.val.card/(n:ℝ))) < _ at hρ
  change _ < mean σ (fun X => (d:ℝ)*(X.val.card/(n:ℝ))) at hσ
  rw [scaled_mean_occupation hn hd] at hρ hσ
  have hdiff : (mean ρ (stateSize G)-mean σ (stateSize G))/N n d ≤
      L d*(2*Transition.h b-1)+52*log (L d) := by
    rw [sub_div]
    change mean ρ (stateSize G) / N n d - mean σ (stateSize G) / N n d ≤
      L d*(2*(z/(1+z))-1)+52*log (L d)
    nlinarith only [hρ,hσ]
  have hp := (div_le_iff₀ hNd).mp hdiff
  change deriv (logInverseBirthGap G) b = mean ρ (stateSize G)-mean σ (stateSize G)-1 at hder
  rw [hder]
  linarith only [hp,mul_comm (N n d) (L d*(2*Transition.h b-1)+52*log (L d))]

theorem compact_derivative_whp (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (CompactDerivativeEvent d B) := by
  filter_upwards [large_degree, rate_high_ready B, event_whp] with d hd hr he
  have hL : 100 ≤ L d := by linarith only [hd.2]
  have hℓ : 0 < log (L d) := log_pos (by linarith)
  have hD : 0 ≤ 1+B+B*(2*(d:ℝ)+1) := by positivity
  intro η hη
  obtain ⟨m,hm⟩ := occupation_band_whp hd.1 hL hr hD hℓ he η hη
  refine ⟨m,fun n hn heven hdn => (hm n hn heven hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro H hH
  exact mem_filter.mpr ⟨mem_univ _,compact_derivative_of_band (hd.1.trans hdn) hd.1 hL hB
    H.val (fun i => (H.property i).le) (mem_filter.mp hH).2⟩

theorem compact_rates_of_band_and_base {n d : ℕ} [Nonempty (Fin n)] (G : Graph n)
    {z B : ℝ} (hz : 1 ≤ z) (hB : z ≤ B) (hN : 0 < N n d)
    (h0 : 1/(2*(n:ℝ)^2) ≤ gap G 1) (hder : CompactDerivativeEvent d B n G) :
    Rates G d (log z) (fun y => y ≤ L d*I z + 52*log (L d)*log z +
      (3*log n+log (1+B)+log (4*(B+2)))/N n d) := by
  apply compact_rates_upper_of_deriv G hz hB hN h0
  filter_upwards [hder inferInstance] with b hb hmem
  exact hb (by simpa only [exp_zero] using exp_le_exp.mpr hmem.1)
    ((exp_le_exp.mpr hmem.2).trans_eq (exp_log (zero_lt_one.trans_le hz)) |>.trans hB)

end
end Transition

#print axioms Transition.compact_derivative_whp
#print axioms Transition.compact_rates_of_band_and_base
