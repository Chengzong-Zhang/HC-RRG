import Transition.GeometryVacancyFieldTailMass
import Transition.GeometryVacancyFieldSlack

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real Vacancy
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {μ : Measure (V → Bool)} [IsProbabilityMeasure μ] {l τ β : ℝ}

/-- The global low mass is dominated by the clipped exterior mass and the
count of roots at which clipping changes the Gibbs product. -/
theorem tail_low_mass_of_vacancy (r : Ready d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : τ ≤ power d (-β)) (u : V → (V → Bool) → ℝ)
    (hp : ∀ w, TailPosterior N μ w (u w))
    (ha : ∀ᵐ ω ∂μ, Aligned l (u v ω, fun j => u (N v j) ω)) :
    let M := (d:ℝ)*(∫ ω, lower τ (u v ω) ∂μ)
    let Rt := (d:ℝ)*(∫ ω, lowExteriorWeight N v u τ (trunc d β) ω ∂μ)
    let E := (d:ℝ)*(∫ ω, tailClippingIndicator N v u τ (trunc d β) ω ∂μ)
    0 ≤ M ∧ M ≤ 1.05*Rt+power d (-β)*E := by
  intro M Rt E
  let m := fun ω => lower τ (u v ω)
  let w := lowExteriorWeight N v u τ (trunc d β)
  let e := tailClippingIndicator N v u τ (trunc d β)
  let P := fun ω => ∏ j, (1 - upper τ (u (N v j) ω))
  have hcap : 0 < trunc d β := rpow_pos_of_pos r.hp _
  have hD : 0 ≤ power d (-β) := rpow_nonneg r.hp.le _
  have hu (w : V) : Measurable (u w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hhigh : MeasurableSet {ω | τ < u v ω} := measurableSet_lt measurable_const (hu v)
  have hP : Measurable P := Finset.measurable_prod _ fun j _ =>
    measurable_const.sub ((hu (N v j)).ite
      (measurableSet_lt measurable_const (hu (N v j))) measurable_const)
  have hm : Measurable m := measurable_const.ite hhigh (hu v)
  have hw : Measurable w := measurable_const.ite hhigh (measurable_const.min hP)
  have he : Measurable e := measurable_const.ite
    ((measurableSet_le (hu v) measurable_const).inter (measurableSet_lt measurable_const hP))
    measurable_const
  have hpw : ∀ᵐ ω ∂μ, (0 ≤ m ω ∧ m ω ≤ power d (-β)) ∧
      (0 ≤ w ω ∧ w ω ≤ trunc d β) ∧ m ω ≤ 1.05*w ω+power d (-β)*e ω := by
    filter_upwards [ha] with ω hω
    by_cases hh : τ < u v ω
    · simp [m,w,e,lower,lowExteriorWeight,tailClippingIndicator,hh,not_le.mpr hh,hD,hcap.le]
    · have hlow := le_of_not_gt hh
      have hpos := (hω.equation hl).1
      obtain ⟨hp',hlog,_⟩ := hω.low_equation r hl hl' hτ hlow
      have hP' : 0 < P ω := hp'
      have hm' : m ω = u v ω := by simp [m,lower,hh]
      have hw' : w ω = min (trunc d β) (P ω) := by simp [w,lowExteriorWeight,hh,P]
      have hw₀ : 0 ≤ w ω := by rw [hw']; exact le_min hcap.le hP'.le
      refine ⟨⟨by simpa only [hm'] using hpos.le,by simpa only [hm'] using hlow.trans hτ⟩,
        ⟨hw₀,by rw [hw']; exact min_le_left _ _⟩,?_⟩
      by_cases hc : trunc d β < P ω
      · have he' : e ω = 1 := if_pos ⟨hlow,hc⟩
        rw [hm',he',mul_one]
        exact (hlow.trans hτ).trans (le_add_of_nonneg_left (by positivity))
      · have he' : e ω = 0 := if_neg fun h => hc h.2
        rw [hm',hw',min_eq_right (le_of_not_gt hc),he',mul_zero,add_zero]
        have hsum : 0 ≤ ∑ j, lower τ (u (N v j) ω) := by
          apply sum_nonneg
          intro j _
          have hj := ((hω.equation hl).2.2.1 j).1
          unfold lower
          split <;> linarith
        have hg : 0 ≤ log (l*P ω/u v ω) := by
          exact hsum.trans (sub_nonneg.mp hlog)
        have hone := (log_nonneg_iff (div_pos (mul_pos hl hP') hpos)).mp hg
        exact (by simpa using ((le_div_iff₀ hpos).mp hone) : u v ω ≤ l*P ω) |>.trans
          (mul_le_mul_of_nonneg_right hl' hP'.le)
  have integrable_box {f : (V → Bool) → ℝ} {K : ℝ} (hf : Measurable f)
      (hK : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ K) : Integrable f μ := by
    apply (integrable_const K).mono' hf.aestronglyMeasurable
    exact hK.mono fun _ hw => by simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
  have hiM := integrable_box hm (hpw.mono fun _ hz => hz.1)
  have hiR := integrable_box hw (hpw.mono fun _ hz => hz.2.1)
  have hiE := integrable_box he (K:=1) (Eventually.of_forall fun ω => by
    unfold e tailClippingIndicator
    split <;> norm_num)
  refine ⟨mul_nonneg r.hp.le (integral_nonneg_of_ae (hpw.mono fun _ hh => hh.1.1)),?_⟩
  have hh := integral_mono_ae hiM
    ((hiR.const_mul 1.05).add (hiE.const_mul (power d (-β)))) (hpw.mono fun _ hz => hz.2.2)
  change (∫ ω, m ω ∂μ) ≤ ∫ ω, 1.05*w ω+power d (-β)*e ω ∂μ at hh
  rw [integral_add (hiR.const_mul _) (hiE.const_mul _),integral_const_mul,integral_const_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh r.hp.le).trans_eq ?_
  change _ = 1.05*((d:ℝ)*∫ ω, w ω ∂μ)+power d (-β)*((d:ℝ)*∫ ω, e ω ∂μ)
  ring

/-- The large-B case of the occupancy profile on the actual Gibbs tail. -/
theorem tail_large_exterior_profile {κ s : ℝ} (r : Ready d β) (hs : Scale d s)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hτ : τ ≤ power d (-β))
    (h₀ : 1.05*power d (-β/5) ≤ 0.01)
    (h₁ : power d (-κ/3)+3*L d*power d (-β/5) ≤ power d (-2*(κ/10)))
    (h₂ : 2.1*power d (-β/6)+power d (-β)*L d^2+1.05*power d (-β/5) ≤
      power d (-2*(κ/10)))
    (hb : 0.48 ≤ h (log l)) (u : V → (V → Bool) → ℝ)
    (hp : ∀ w, TailPosterior N μ w (u w))
    (ha : ∀ᵐ ω ∂μ, Aligned l (u v ω, fun j => u (N v j) ω)) :
    let B := (d:ℝ)*(∫ ω, upper τ (u v ω) ∂μ)
    let M := (d:ℝ)*(∫ ω, lower τ (u v ω) ∂μ)
    let Rt := (d:ℝ)*(∫ ω, lowExteriorWeight N v u τ (trunc d β) ω ∂μ)
    let E := (d:ℝ)*(∫ ω, tailClippingIndicator N v u τ (trunc d β) ω ∂μ)
    (1+β/5)*L d ≤ B → B ≤ h (log l)*s+power d (-κ/3) →
    Rt ≤ 2*power d (-β/6) → E ≤ L d^2 →
    ∃ x ∈ Set.Ioc (0:ℝ) 0.15, -0.1 ≤ log l-x ∧
      slope d s x (log l) ≤ power d (-2*(κ/10)) ∧
      |(B+M)-(L d+log l-log x)| ≤ power d (-2*(κ/10)) := by
  intro B M Rt E hB hB' hRt hE
  obtain ⟨hm,hm'⟩ := tail_low_mass_of_vacancy (v:=v) r hl hl' hτ u hp ha
  have he : exp (log l) ≤ 1.05 := by rwa [exp_log hl]
  apply Field.large_exterior r hs h₀ h₁ h₂ he hb hB hB' hm
  have ha := mul_le_mul_of_nonneg_left hRt (by norm_num : 0 ≤ (1.05:ℝ))
  have hc := mul_le_mul_of_nonneg_left hE (show 0 ≤ power d (-β) from rpow_nonneg r.hp.le _)
  exact hm'.trans ((add_le_add ha hc).trans_eq (by ring))

end
end Transition.Band

#print axioms Transition.Band.tail_low_mass_of_vacancy
#print axioms Transition.Band.tail_large_exterior_profile
