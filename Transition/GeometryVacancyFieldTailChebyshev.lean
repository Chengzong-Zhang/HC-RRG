import Transition.GeometryVacancyFieldTailVariance

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore
open scoped Topology

private theorem tail_chebyshev_sq {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => (f ω)^2) ν)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ ω, if δ < |f ω| then (1:ℝ) else 0 ∂ν) ≤ (∫ ω, (f ω)^2 ∂ν)/δ^2 := by
  let I := fun ω => if δ < |f ω| then (1:ℝ) else 0
  have hm : Measurable I := measurable_const.ite
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)) measurable_const
  have hj : Integrable I ν := (integrable_const 1).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by unfold I; split <;> norm_num)
  have hpoint (ω : Ω) : δ^2*I ω ≤ (f ω)^2 := by
    unfold I
    split
    next h =>
      rw [mul_one,← sq_abs (f ω)]
      exact pow_le_pow_left₀ hδ.le h.le _
    next h => simpa only [mul_zero] using sq_nonneg (f ω)
  have h₀ := integral_mono (hj.const_mul (δ^2)) hi hpoint
  rw [integral_const_mul] at h₀
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa only [mul_comm] using h₀)

/-- Chebyshev at the manuscript's threshold γ for the centered residual.
The exceptional mass is relative to d P_H. -/
theorem tail_residual_outlier {V : Type} {d : ℕ} {ν : Measure (V → Bool)}
    [IsProbabilityMeasure ν] {l β q τ : ℝ} {x : (V → Bool) → Star d}
    (wide : Field.Wide d β) (hl : 0 < l) (hq : 0 < q) (hqt : q ≤ τ)
    (ht : τ ≤ power d (-β)) (hx : Measurable x) (ha : ∀ᵐ ω ∂ν, Aligned l (x ω)) :
    let r := fun ω => lowResidual q τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
    let C := (d:ℝ)*(∫ ω, r ω ∂ν)
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    let γ := Field.gamma d β
    (∫ ω, (Ar ω-C)^2 ∂ν) ≤ 1800*(d:ℝ)*power d (-β)*L d*P →
    (∫ ω, if γ < |Ar ω-C| then (1:ℝ) else 0 ∂ν) ≤
      power d (-(β/1000))*(d:ℝ)*P := by
  intro r Ar C P γ hVar
  have hD : 0 ≤ power d (-β) := rpow_nonneg wide.hp.le _
  have hsmall : power d (-β) ≤ 0.01 := by
    have hh : power d (-β) ≤ Vacancy.tiny d β :=
      rpow_le_rpow_of_exponent_le wide.toReady.one (by linarith [wide.pos])
    linarith only [hh,wide.negligible]
  have hres : Measurable (lowResidual q τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id)
    (((measurable_log.comp (measurable_const.sub (measurable_id.div_const _))).neg).sub_const _)
  have hA : Measurable Ar := Finset.measurable_sum _ fun j _ =>
    hres.comp ((measurable_pi_apply j).comp hx.snd)
  have hAR : ∀ᵐ ω ∂ν, |Ar ω| ≤ (d:ℝ)*(4*power d (-β)) := by
    filter_upwards [ha] with ω hw
    have he := hw.equation hl
    have hb (j : Fin d) : |lowResidual q τ ((x ω).2 j)| ≤ 4*power d (-β) := by
      have hv := lowWeight_control hq hqt ht hsmall (he.2.2.1 j).1.le
      exact hv.2.trans (by linarith only [hv.1.2])
    exact (abs_sum_le_sum_abs _ _).trans (by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => hb j)))
  have hA2 : Integrable (fun ω => (Ar ω-C)^2) ν := by
    apply (integrable_const (μ:=ν) (((d:ℝ)*(4*power d (-β))+|C|)^2)).mono'
      ((hA.sub_const C).pow_const 2).aestronglyMeasurable
    filter_upwards [hAR] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Ar ω-C))]
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (Ar ω-C))
      ((abs_sub _ _).trans (add_le_add_right hw _)) 2)
  have hγ : 0 < γ := (Field.gamma_small wide).1
  have h₀ := tail_chebyshev_sq (hA.sub_const C) hA2 hγ
  have h₁ : power d (-β)/γ^2 = power d (-β/2) := by
    unfold γ Field.gamma power
    rw [← rpow_mul_natCast wide.hp.le,← rpow_sub wide.hp]
    congr 1
    ring
  have hP : 0 ≤ P := integral_nonneg (fun ω => by unfold highIndicator; split <;> norm_num)
  have hp : 0 ≤ (d:ℝ)*P := mul_nonneg wide.hp.le hP
  have hcost := wide.budget (show -β/2+β/1000 ≤ -(β/1000) by linarith [wide.pos])
  have hsmall' : 1800*L d*power d (-β/2) ≤ power d (-(β/1000)) := by
    have hL : 1800*L d ≤ 100000*(L d)^2 := by nlinarith [wide.hL,sq_nonneg (L d-1)]
    exact (mul_le_mul_of_nonneg_right hL (rpow_nonneg wide.hp.le _)).trans hcost
  refine h₀.trans ((div_le_div_of_nonneg_right hVar (sq_nonneg γ)).trans ?_)
  have heq : (1800*(d:ℝ)*power d (-β)*L d*P)/γ^2 =
      (1800*L d*(power d (-β)/γ^2))*((d:ℝ)*P) := by ring
  rw [heq,h₁]
  exact (mul_le_mul_of_nonneg_right hsmall' hp).trans_eq (by ring)

end
end Transition.Band

#print axioms Transition.Band.tail_residual_outlier
