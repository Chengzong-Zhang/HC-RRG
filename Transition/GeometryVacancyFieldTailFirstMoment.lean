import Transition.GeometryVacancyFieldTailEnergyBound

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

private theorem tail_weighted_cs {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {r w : Ω → ℝ} (hr : Measurable r) (hw : Measurable w)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᵐ ω ∂ν, 0 ≤ w ω ∧ w ω ≤ K ∧ |r ω| ≤ 2*w ω) :
    (∫ ω, |r ω| ∂ν) ≤ √((∫ ω, w ω ∂ν)*(∫ ω, (r ω)^2/w ω ∂ν)) := by
  let e := fun ω => (r ω)^2/w ω
  let a := fun ω => √(w ω)
  let b := fun ω => √(e ω)
  have hm : Measurable e := (hr.pow_const 2).div hw
  have hb : ∀ᵐ ω ∂ν, 0 ≤ e ω ∧ e ω ≤ 4*K ∧ w ω*e ω = (r ω)^2 := by
    filter_upwards [h] with ω hw
    rcases hw.1.eq_or_lt with h₀|h₀
    · have hr' : r ω = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa [← h₀] using hw.2.2) (abs_nonneg _))
      simp [e,hr',hK]
    · refine ⟨div_nonneg (sq_nonneg _) h₀.le,?_,?_⟩
      · change (r ω)^2/w ω ≤ 4*K
        apply (div_le_iff₀ h₀).mpr
        have hh := pow_le_pow_left₀ (abs_nonneg _) hw.2.2 2
        rw [sq_abs] at hh
        linarith only [hh,mul_le_mul_of_nonneg_left hw.2.1 h₀.le]
      · unfold e
        rw [mul_comm,div_mul_cancel₀ _ h₀.ne']
  have hp : ∀ᵐ ω ∂ν, a ω*b ω = |r ω| ∧ (a ω)^2 = w ω ∧ (b ω)^2 = e ω := by
    filter_upwards [h,hb] with ω hω he
    refine ⟨?_,sq_sqrt hω.1,sq_sqrt he.1⟩
    unfold a b
    rw [← sqrt_mul hω.1,he.2.2,sqrt_sq_eq_abs]
  have hLa : MemLp a (ENNReal.ofReal (2:ℝ)) ν :=
    MemLp.of_bound (hw.sqrt.aestronglyMeasurable) (√K) (h.mono fun ω hω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_sqrt hω.2.1)
  have hLb : MemLp b (ENNReal.ofReal (2:ℝ)) ν :=
    MemLp.of_bound (hm.sqrt.aestronglyMeasurable) (√(4*K)) (hb.mono fun ω hω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_sqrt hω.2.1)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun ω => sqrt_nonneg (w ω)) (Eventually.of_forall fun ω => sqrt_nonneg (e ω))
    hLa hLb
  simp only [rpow_two,← sqrt_eq_rpow] at hCS
  have hwa : (∫ ω, (a ω)^2 ∂ν) = ∫ ω, w ω ∂ν := integral_congr_ae (hp.mono fun _ hω => hω.2.1)
  have hwb : (∫ ω, (b ω)^2 ∂ν) = ∫ ω, e ω ∂ν := integral_congr_ae (hp.mono fun _ hω => hω.2.2)
  have hab : (∫ ω, a ω*b ω ∂ν) = ∫ ω, |r ω| ∂ν := integral_congr_ae (hp.mono fun _ hω => hω.1)
  rw [hab,hwa,hwb,← sqrt_mul (integral_nonneg_of_ae (h.mono fun _ hω => hω.1))] at hCS
  exact hCS

/-- The first-moment bound at lines 1816–1818, including its vanishing
power bound at the occupied-set scale of the paper. -/
theorem tail_residual_first_moment {V : Type} {d : ℕ} {ν : Measure (V → Bool)}
    [IsProbabilityMeasure ν] {l β q τ : ℝ} {x : (V → Bool) → Star d}
    (wide : Field.Wide d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hq : Field.Reference d l q) (hτ : power d (-β)/2 ≤ τ)
    (ht : τ ≤ power d (-β)) (hx : Measurable x) (ha : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hM : (d:ℝ)*(∫ ω, lower τ (x ω).1 ∂ν) ≤ 2*L d) :
    let r := fun ω => lowResidual q τ (x ω).1
    let W := ∫ ω, lowWeight q τ (x ω).1 ∂ν
    let E := ∫ ω, (r ω)^2/lowWeight q τ (x ω).1 ∂ν
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    E ≤ 100*L d*P → (d:ℝ)*P ≤ 2*y d β →
    (d:ℝ)*(∫ ω, |r ω| ∂ν) ≤ (d:ℝ)*√(W*E) ∧
      (d:ℝ)*√(W*E) ≤ 20*L d*√((d:ℝ)*P) ∧
      (d:ℝ)*(∫ ω, |r ω| ∂ν) ≤ power d (-(β/1000)) := by
  intro r W E P hE hP
  let w := fun ω => lowWeight q τ (x ω).1
  let e := fun ω => (r ω)^2/w ω
  let K := 2*power d (-β)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (rpow_nonneg wide.hp.le _)
  have hsmall : power d (-β) ≤ 0.01 := by
    have hh : power d (-β) ≤ tiny d β :=
      rpow_le_rpow_of_exponent_le wide.toReady.one (by linarith [wide.pos])
    linarith only [hh,wide.negligible]
  have hscale := Field.reference_scale wide hl hl' hq
  have hqt := hscale.2.1.trans hτ
  have hrm : Measurable r := (measurable_const.ite
    (measurableSet_lt measurable_const hx.fst)
    (((measurable_log.comp (measurable_const.sub (hx.fst.div_const _))).neg).sub_const _))
  have hwm : Measurable w := measurable_const.ite
    (measurableSet_lt measurable_const hx.fst) (hx.fst.add_const q)
  have him : Measurable (fun ω => lower τ (x ω).1) :=
    measurable_const.ite (measurableSet_lt measurable_const hx.fst) hx.fst
  have hctrl : ∀ᵐ ω ∂ν, 0 ≤ w ω ∧ w ω ≤ K ∧ |r ω| ≤ 2*w ω := by
    filter_upwards [ha] with ω hh
    have hv := lowWeight_control hq.1 hqt ht hsmall (hh.equation hl).1.le
    exact ⟨hv.1.1,hv.1.2,hv.2⟩
  have hWnn : 0 ≤ W := integral_nonneg_of_ae (hctrl.mono fun _ h => h.1)
  have hEnn : 0 ≤ E := integral_nonneg_of_ae (hctrl.mono fun _ h => div_nonneg (sq_nonneg _) h.1)
  have hW : (d:ℝ)*W ≤ 4*L d := by
    have hwi : Integrable w ν := (integrable_const K).mono' hwm.aestronglyMeasurable
      (hctrl.mono fun _ h => by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2.1)
    have hmi : Integrable (fun ω => lower τ (x ω).1) ν :=
      (integrable_const 1).mono' him.aestronglyMeasurable (by
        filter_upwards [ha] with ω hh
        have he := hh.equation hl
        have hθ : l/(1+l) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        unfold lower
        split
        · simp
        · rw [Real.norm_eq_abs,abs_of_nonneg he.1.le]
          exact he.2.1.trans hθ)
    have hh := integral_mono_ae hwi (hmi.add (integrable_const q)) (by
      apply Eventually.of_forall
      intro ω
      change w ω ≤ lower τ (x ω).1+q
      by_cases h : τ < (x ω).1 <;> simp [w,lowWeight,lower,h,hq.1.le])
    change W ≤ ∫ ω, lower τ (x ω).1+q ∂ν at hh
    rw [integral_add hmi (integrable_const q)] at hh
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
    have hmul := mul_le_mul_of_nonneg_left hh wide.hp.le
    linarith only [hmul,hM,hscale.1,wide.hL]
  have hcs := mul_le_mul_of_nonneg_left (tail_weighted_cs hrm hwm hK hctrl) wide.hp.le
  have hLn : 0 ≤ L d := by linarith [wide.hL]
  have hsq : (d:ℝ)^2*(W*E) ≤ 400*L d^2*((d:ℝ)*P) := by
    calc
      _ = ((d:ℝ)*W)*((d:ℝ)*E) := by ring
      _ ≤ (4*L d)*((d:ℝ)*E) := mul_le_mul_of_nonneg_right hW (mul_nonneg wide.hp.le hEnn)
      _ ≤ (4*L d)*((d:ℝ)*(100*L d*P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE wide.hp.le) (by positivity)
      _ = (400*L d^2)*((d:ℝ)*P) := by ring
  refine ⟨hcs,?_,hcs.trans ?_⟩
  · have hPn : 0 ≤ P := integral_nonneg (fun ω => by unfold highIndicator; split <;> norm_num)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (mul_nonneg hWnn hEnn),mul_pow,sq_sqrt (mul_nonneg wide.hp.le hPn)]
    exact hsq.trans_eq (by ring)
  have hsq' := hsq.trans ((mul_le_mul_of_nonneg_left hP
    (by positivity : 0 ≤ 400*L d^2)).trans_eq (show (400*L d^2)*(2*y d β) =
      800*L d^2*y d β by ring))
  have hpow : 800*L d^2*y d β ≤ (power d (-(β/1000)))^2 := by
    have hh := wide.budget (show -(β/100)+β/1000 ≤ -(2*(β/1000)) by linarith [wide.pos])
    have h₀ : 800*L d^2*y d β ≤ 100000*L d^2*y d β := by
      have hy : 0 ≤ y d β := rpow_nonneg wide.hp.le _
      nlinarith only [mul_nonneg (sq_nonneg (L d)) hy]
    unfold y at h₀
    have he : (power d (-(β/1000)))^2 = power d (-(2*(β/1000))) := by
      unfold power
      rw [← rpow_mul_natCast wide.hp.le]
      congr 1
      ring
    rw [he]
    exact h₀.trans hh
  apply le_of_sq_le_sq _ (rpow_nonneg wide.hp.le _)
  rw [mul_pow,sq_sqrt (mul_nonneg hWnn hEnn)]
  exact hsq'.trans hpow

end
end Transition.Band

#print axioms Transition.Band.tail_residual_first_moment
