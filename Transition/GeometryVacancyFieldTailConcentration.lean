import Transition.GeometryVacancyFieldTailChebyshev
import Transition.GeometryVacancyFieldTailFirstMoment
import Transition.GeometryVacancyFieldLoss

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy

/-- Good roots are low with exactly one high neighbor and small
uncentered residual row. The bad mass is subtracted on that same star. -/
theorem tail_solo_concentration {V : Type} {d : ℕ} {ν : Measure (V → Bool)}
    [IsProbabilityMeasure ν] {β q τ : ℝ} {x : (V → Bool) → Star d}
    (wide : Field.Wide d β) (hx : Measurable x) :
    let r := fun ω => lowResidual q τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
    let C := (d:ℝ)*(∫ ω, r ω ∂ν)
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    let U := fun ω => (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1
    let a := power d (-(β/1000))
    let γ := Field.gamma d β
    (d:ℝ)*(∫ ω, |r ω| ∂ν) ≤ a →
    0.9*(d:ℝ)*P ≤ (∫ ω, if U ω then (1:ℝ) else 0 ∂ν) →
    (∫ ω, if γ < |Ar ω-C| then (1:ℝ) else 0 ∂ν) ≤ a*(d:ℝ)*P →
    (0.9-a)*(d:ℝ)*P ≤ ∫ ω, if U ω ∧ |Ar ω| ≤ 2*a then (1:ℝ) else 0 ∂ν := by
  intro r Ar C P U a γ h1 hu hb
  let G := fun ω => U ω ∧ |Ar ω| ≤ 2*a
  let B := fun ω => γ < |Ar ω-C|
  let I (T : (V → Bool) → Prop) := fun ω => if T ω then (1:ℝ) else 0
  have hc : |C| ≤ a := by
    unfold C
    rw [abs_mul,abs_of_nonneg wide.hp.le]
    exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) wide.hp.le).trans h1
  have hγ : γ ≤ a := rpow_le_rpow_of_exponent_le wide.toReady.one (by linarith [wide.pos])
  have hpoint (ω : V → Bool) : I U ω ≤ I G ω+I B ω := by
    by_cases hh : U ω
    · by_cases hg : |Ar ω| ≤ 2*a
      · simp [I,G,hh,hg]
        split <;> norm_num
      · have hbad : B ω := by
          apply lt_of_not_ge
          intro hh
          have htri := abs_sub_le (Ar ω) C 0
          rw [sub_zero,sub_zero] at htri
          exact hg (by linarith only [htri,hh,hγ,hc])
        simp [I,G,hh,hg,hbad]
    · simp [I,hh]
      split <;> split <;> norm_num
  have hmH : Measurable (highIndicator τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const
  have hmR : Measurable (lowResidual q τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id)
    (((measurable_log.comp (measurable_const.sub (measurable_id.div_const _))).neg).sub_const _)
  have hrow : Measurable Ar := Finset.measurable_sum _ fun j _ =>
    hmR.comp ((measurable_pi_apply j).comp hx.snd)
  have hsum : Measurable (fun ω => ∑ j, highIndicator τ ((x ω).2 j)) :=
    Finset.measurable_sum _ fun j _ => hmH.comp ((measurable_pi_apply j).comp hx.snd)
  have hmU : MeasurableSet {ω | U ω} := (measurableSet_le hx.fst measurable_const).inter
    (measurableSet_eq_fun hsum measurable_const)
  have hmG : MeasurableSet {ω | G ω} := hmU.inter
    (measurableSet_le (continuous_abs.measurable.comp hrow) measurable_const)
  have hmB : MeasurableSet {ω | B ω} := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hrow.sub_const C))
  have hI {T : (V → Bool) → Prop} (hT : MeasurableSet {ω | T ω}) : Integrable (I T) ν :=
    (integrable_const 1).mono' (measurable_const.ite hT measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => by unfold I; split <;> norm_num)
  have hh := integral_mono (hI hmU) ((hI hmG).add (hI hmB)) hpoint
  change (∫ ω, I U ω ∂ν) ≤ ∫ ω, I G ω+I B ω ∂ν at hh
  rw [integral_add (hI hmG) (hI hmB)] at hh
  have hprev : (∫ ω, I U ω ∂ν) = ∫ ω, if U ω then (1:ℝ) else 0 ∂ν := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by by_cases h : U ω <;> simp [I,h]
  have hbad : (∫ ω, I B ω ∂ν) = ∫ ω, if γ < |Ar ω-C| then (1:ℝ) else 0 ∂ν := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by by_cases h : γ < |Ar ω-C| <;> simp [I,B,h]
  have hgood : (0.9-a)*(d:ℝ)*P ≤ ∫ ω, I G ω ∂ν := by linarith only [hh,hu,hb,hprev,hbad]
  refine hgood.trans_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  by_cases h : U ω ∧ |Ar ω| ≤ 2*a <;> simp [I,G,h]

/-- Local Gibbs estimate at a low root with exactly one high neighbor.
It uses the noncentered residual controlled by the concentration result. -/
theorem Aligned.tail_solo_site {d : ℕ} {x : Star d} {l q τ β ε : ℝ}
    (ha : Aligned l x) (wide : Field.Wide d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hq : Field.Reference d l q) (hτ : power d (-β)/2 ≤ τ) (ht : τ ≤ power d (-β))
    (hx : x.1 ≤ τ) (hc : (∑ j, highIndicator τ (x.2 j)) = 1)
    (hAr : |∑ j, lowResidual q τ (x.2 j)| ≤ ε) :
    let θ := l/(1+l)
    let err := ε+2*power d (-β)+6*L d*power d (-β)
    Field.z l x.1 ≤ Field.z l q+err-log (1-θ) ∧ (1-θ-err)*q ≤ x.1 := by
  intro θ err
  have hr := wide.toReady
  have hD : 0 ≤ power d (-β) := rpow_nonneg wide.hp.le _
  have hsmall : power d (-β) ≤ 0.01 := by
    have hh : power d (-β) ≤ tiny d β :=
      rpow_le_rpow_of_exponent_le hr.one (by linarith [wide.pos])
    linarith only [hh,wide.negligible]
  have hqD := (Field.reference_scale wide hl hl' hq).2.1
  have hq' : q ≤ 0.01 := by linarith only [hqD,hsmall]
  have hθ₀ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : θ ≤ 0.514 := by unfold θ; rw [div_le_iff₀ (by positivity)]; linarith
  have hθ₁ : θ < 1 := hθ'.trans_lt (by norm_num)
  have he := ha.equation hl
  have hp₀ : x.1 ≤ power d (-β) := hx.trans ht
  have hrow : (∑ j, x.2 j) ≤ Field.z l x.1 := by
    rw [he.2.2.2]
    exact sum_le_sum fun j _ => Field.phi_lower he.1.le (he.2.2.1 j).1.le (he.2.2.1 j).2.2
  have hlow : Field.z l x.1 ≤ (∑ j, Field.phi q (x.2 j))+6*L d*power d (-β) := by
    have h₁ (j : Fin d) : Field.phi x.1 (x.2 j) ≤ Field.phi q (x.2 j)+3*x.1*x.2 j := by
      obtain ⟨hp,hq',_⟩ := he.2.2.1 j
      have hp' : x.2 j ≤ 0.514 := hq'.trans hθ'
      linarith only [(Field.phi_cost he.1.le (hp₀.trans hsmall) hp.le hp').2,
        (Field.phi_cost hq.1.le (show q ≤ 0.01 from by linarith only [hqD,hsmall])
          hp.le hp').1]
    have hh := sum_le_sum (s:=univ) (fun j _ => h₁ j)
    rw [sum_add_distrib,← mul_sum,← he.2.2.2] at hh
    have h₃ := Field.self_field_cost hr he.1 hp₀ (he.2.1.trans_lt hθ₁) hl hl'
    have h₄ := mul_le_mul_of_nonneg_left hrow (by linarith only [he.1] : 0 ≤ 3*x.1)
    linarith only [hh,h₃,h₄]
  let H := univ.filter fun j : Fin d => τ < x.2 j
  have hcard : H.card = 1 := by
    have hc' : (H.card:ℝ) = 1 := by
      unfold H
      rw [← sum_boole]
      exact hc
    exact_mod_cast hc'
  have hhigh : (∑ j, highResidual q τ (x.2 j)) ≤
      2*power d (-β)-log (1-θ) := by
    have hsum : (∑ j, highResidual q τ (x.2 j)) =
        ∑ j ∈ H, (Field.phi q (x.2 j)-Field.phi q q) := by
      simp only [H,highResidual,← sum_filter]
    obtain ⟨j,hj⟩ := card_eq_one.mp hcard
    rw [hsum,hj,sum_singleton]
    have hj' := he.2.2.1 j
    have hp' := hj'.2.1.trans hθ'
    have h₁ := (Field.phi_cost hq.1.le hq' hj'.1.le hp').2
    have h₂ := log_le_log (sub_pos.mpr hθ₁) (sub_le_sub_left hj'.2.1 1)
    rw [show Field.phi 0 (x.2 j) = -log (1-x.2 j) by simp [Field.phi]] at h₁
    have hbase : 0 ≤ Field.phi q q := hq.1.le.trans (Field.phi_diag hq.1.le hq').1
    have hprod : 3*q*x.2 j ≤ 2*power d (-β) := by
      refine (mul_le_mul_of_nonneg_left hp' (show 0 ≤ 3*q by linarith [hq.1])).trans ?_
      linarith only [hqD,hD]
    linarith only [h₁,h₂,hprod,hbase]
  have hsplit : (∑ j, Field.phi q (x.2 j)) =
      Field.z l q+(∑ j, lowResidual q τ (x.2 j))+(∑ j, highResidual q τ (x.2 j)) := by
    have hz : Field.z l q = ∑ _ : Fin d, Field.phi q q := by
      rw [hq.2.2]
      simp
    rw [hz,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hi : τ < x.2 j <;> simp [lowResidual,highResidual,hi] <;> ring
  have hmain : Field.z l x.1 ≤ Field.z l q+err-log (1-θ) := by
    unfold err
    linarith only [hlow,hhigh,hsplit,le_abs_self (∑ j, lowResidual q τ (x.2 j)),hAr]
  have herr : 0 ≤ err := by
    unfold err
    have hε := (abs_nonneg _).trans hAr
    have hL : 0 ≤ L d := by linarith [wide.hL]
    positivity
  exact ⟨hmain,Field.ratio_lower hl hq.1 (by linarith) he.1 hθ₀ hθ₁ herr hmain⟩

end
end Transition.Band

#print axioms Transition.Band.tail_solo_concentration
#print axioms Transition.Band.Aligned.tail_solo_site
