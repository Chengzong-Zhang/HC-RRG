import Transition.GeometryVacancyFieldTailEnergySemantic
import Transition.GeometryVacancyFieldReferenceLower

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

private theorem box_integrable {f : (V → Bool) → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ᵐ ω ∂ν, 0 ≤ f ω ∧ f ω ≤ B) : Integrable f ν :=
  (integrable_const B).mono' hf.aestronglyMeasurable (hB.mono fun _ h => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)

set_option maxHeartbeats 650000 in
/-- The high-to-low charge used at lines 1838–1842, transported with
both endpoints referring to the same tail star. -/
theorem CoverLimit.tail_high_charge (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l β τ : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (r : Ready d β)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hτ : power d (-β)/2 ≤ τ)
    (hx : Measurable x) (ha : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hno : ∀ᵐ ω ∂ν, Nonatom τ (x ω))
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω))) :
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    let H := fun ω => highIndicator τ (x ω).1
    let dH := fun ω => ∑ j, highIndicator τ ((x ω).2 j)
    (∫ ω, (x ω).1*dH ω ∂ν) ≤ (∫ ω, H ω*Field.z l (x ω).1 ∂ν) ∧
      (∫ ω, H ω*Field.z l (x ω).1 ∂ν) ≤ (β*L d+log 2.1)*P := by
  intro P H dH
  let K := β*L d+log 2.1
  let f := highIndicator τ
  let g : ℝ → ℝ := fun p => min 1 (max 0 p)
  have hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1 := fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1 := fun _ => by unfold f highIndicator; split <;> norm_num
  have hθ : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hcoef : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), 0 ≤ coord (x ω) i ∧ coord (x ω) i ≤ 1 ∧
      coord (x ω) i ≠ τ ∧
      Tendsto (fun k => coord (msgStar N v ω l (R k)) i) atTop (𝓝 (coord (x ω) i)) := by
    filter_upwards [ha,hno,hlim] with ω hw hω hh
    have he := hw.equation hl
    intro i
    cases i with
    | none => exact ⟨he.1.le,he.2.1.trans hθ.le,hω.1,hh.fst_nhds⟩
    | some j =>
      exact ⟨(he.2.2.1 j).1.le,(he.2.2.1 j).2.1.trans hθ.le,hω.2 j,
        (tendsto_pi_nhds.mp hh.snd_nhds) j⟩
  have hfg : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun k => f (coord (msgStar N v ω l (R k)) i)) atTop (𝓝 (f (coord (x ω) i))) := by
    filter_upwards [hcoef] with ω hw i
    obtain ⟨_,_,hne,hc⟩ := hw i
    rcases lt_or_gt_of_ne hne with hh|hh
    · apply tendsto_const_nhds.congr'
      filter_upwards [hc.eventually (gt_mem_nhds hh)] with k hk
      simp [f,highIndicator,not_lt_of_ge hh.le,not_lt_of_ge hk.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hc.eventually (lt_mem_nhds hh)] with k hk
      simp [f,highIndicator,hh,hk]
  have hgcont : Continuous g := continuous_const.min (continuous_const.max continuous_id)
  have hgl := hcoef.mono fun ω hw i => (hgcont.tendsto _).comp (hw i).2.2.2
  have hge : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), g (coord (x ω) i) = coord (x ω) i := by
    filter_upwards [hcoef] with ω hw i
    exact (min_eq_right (show max 0 (coord (x ω) i) ≤ 1 by simpa only [max_eq_right (hw i).1]
      using (hw i).2.1)).trans (max_eq_right (hw i).1)
  have hflip := h.tail_edge_flip rev (l:=l) (R:=R) (x:=x) f g hf hg hfg hgl
  have heqL : (∫ ω, starCut f g (x ω) ∂ν) = ∫ ω, H ω*(∑ j, (x ω).2 j) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hge] with ω hw
    change H ω*(∑ j, g (coord (x ω) (some j))) = _
    rw [sum_congr rfl (fun j _ => hw (some j))]
    rfl
  have heqR : (∫ ω, starCut g f (x ω) ∂ν) = ∫ ω, (x ω).1*dH ω ∂ν := by
    apply integral_congr_ae
    filter_upwards [hge] with ω hw
    change g (coord (x ω) none)*dH ω = _
    rw [hw none]
    rfl
  rw [heqL,heqR] at hflip
  have hloc : ∀ᵐ ω ∂ν, 0 ≤ H ω*(∑ j, (x ω).2 j) ∧
      H ω*(∑ j, (x ω).2 j) ≤ H ω*Field.z l (x ω).1 ∧
      H ω*Field.z l (x ω).1 ≤ K*H ω := by
    filter_upwards [ha] with ω hw
    have he := hw.equation hl
    have hrow : (∑ j, (x ω).2 j) ≤ Field.z l (x ω).1 := by
      rw [he.2.2.2]
      exact sum_le_sum fun j _ => Field.phi_lower he.1.le (he.2.2.1 j).1.le (he.2.2.1 j).2.2
    refine ⟨mul_nonneg (hf _).1 (sum_nonneg fun j _ => (he.2.2.1 j).1.le),
      mul_le_mul_of_nonneg_left hrow (hf _).1,?_⟩
    by_cases hh : τ < (x ω).1
    · have hD : 0 < power d (-β) := rpow_pos_of_pos r.hp _
      have hp : 0 < 1-(x ω).1 := sub_pos.mpr (he.2.1.trans_lt hθ)
      have hrat : l*(1-(x ω).1)/(x ω).1 ≤ 2.1/power d (-β) := by
        rw [div_le_div_iff₀ he.1 hD]
        have h₀ : l*(1-(x ω).1) ≤ 1.05 :=
          (mul_le_of_le_one_right hl.le (by linarith [he.1])).trans hl'
        linarith only [mul_le_mul_of_nonneg_right h₀ hD.le,hτ.trans hh.le]
      have hZ := log_le_log (div_pos (mul_pos hl hp) he.1) hrat
      rw [log_div (by norm_num) hD.ne',power,log_rpow r.hp] at hZ
      have hK' : Field.z l (x ω).1 ≤ K := by
        change log (l*(1-(x ω).1)/(x ω).1) ≤ β*log d+log 2.1
        linarith only [hZ]
      simpa [H,highIndicator,hh] using hK'
    · simp [H,highIndicator,hh]
  have hmH : Measurable H := measurable_const.ite
    (measurableSet_lt measurable_const hx.fst) measurable_const
  have hmRow : Measurable (fun ω => ∑ j, (x ω).2 j) := Finset.measurable_sum univ fun j (_ : j ∈ univ) =>
    (measurable_pi_apply j).comp hx.snd
  have hmZ : Measurable (fun ω => Field.z l (x ω).1) :=
    measurable_log.comp ((measurable_const.mul (measurable_const.sub hx.fst)).div hx.fst)
  have hiH : Integrable H ν := box_integrable hmH (Eventually.of_forall fun ω => hf (x ω).1)
  have hiR : Integrable (fun ω => H ω*(∑ j, (x ω).2 j)) ν :=
    box_integrable (hmH.mul hmRow) (B:=K) (hloc.mono fun ω hw => by
      have hz := hw.2.1.trans hw.2.2
      exact ⟨hw.1,hz.trans (mul_le_of_le_one_right
        (add_nonneg (mul_nonneg r.pos.le (by linarith [r.hL])) (log_nonneg (by norm_num))) (hf _).2)⟩)
  have hiZ : Integrable (fun ω => H ω*Field.z l (x ω).1) ν :=
    box_integrable (hmH.mul hmZ) (B:=K) (hloc.mono fun ω hw => by
      exact ⟨hw.1.trans hw.2.1,hw.2.2.trans (mul_le_of_le_one_right
        (add_nonneg (mul_nonneg r.pos.le (by linarith [r.hL])) (log_nonneg (by norm_num))) (hf _).2)⟩)
  rw [← hflip]
  refine ⟨integral_mono_ae hiR hiZ (hloc.mono fun _ hw => hw.2.1),?_⟩
  have hh := integral_mono_ae hiZ (hiH.const_mul K) (hloc.mono fun _ hw => hw.2.2)
  rwa [integral_const_mul] at hh

set_option maxHeartbeats 800000 in
/-- The last contradiction in §6 on an actual tail star. It needs the
noncentered good-point mass and energy already proved in the preceding steps. -/
theorem CoverLimit.tail_reference_of_concentration (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l q β τ : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (wide : Field.Wide d β)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hq : Field.Reference d l q)
    (hτ : power d (-β)/2 ≤ τ) (ht : τ ≤ power d (-β))
    (hx : Measurable x) (ha : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hno : ∀ᵐ ω ∂ν, Nonatom τ (x ω))
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω))) :
    let r := fun ω => lowResidual q τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
    let E := ∫ ω, (r ω)^2/lowWeight q τ (x ω).1 ∂ν
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    let a := power d (-(β/1000))
    let U := fun ω => (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1 ∧ |Ar ω| ≤ 2*a
    E ≤ 100*L d*P →
    (0.9-a)*(d:ℝ)*P ≤ (∫ ω, if U ω then 1 else 0 ∂ν) →
    P = 0 ∧ ∀ᵐ ω ∂ν, (x ω).1 = q := by
  intro r Ar E P a U hE hU
  let H := fun ω => highIndicator τ (x ω).1
  let dH := fun ω => ∑ j, highIndicator τ ((x ω).2 j)
  let I := fun ω => if U ω then (1:ℝ) else 0
  let D := power d (-β)
  have hr := wide.toReady
  have hL : 0 < L d := by linarith [wide.hL]
  have ha₀ : 0 ≤ a := rpow_nonneg wide.hp.le _
  have hD₀ : 0 ≤ D := rpow_nonneg wide.hp.le _
  have hDa : D ≤ a := rpow_le_rpow_of_exponent_le hr.one (by linarith [wide.pos])
  have haBudget : 100000*L d^2*a ≤ 1 := by
    exact (wide.budget (show -(β/1000)+β/1000 ≤ (0:ℝ) by linarith)).trans_eq
      (show power d 0 = 1 from rpow_zero _)
  have hLa : L d*a ≤ 0.00001 := by
    have h₀ : L d ≤ L d^2 := by nlinarith [wide.hL,sq_nonneg (L d-1)]
    linarith only [haBudget,mul_le_mul_of_nonneg_right h₀ ha₀]
  have ha' : a ≤ 0.00001 := (le_mul_of_one_le_left ha₀ wide.hL).trans hLa
  have hP₀ : 0 ≤ P := integral_nonneg fun _ => by unfold highIndicator; split <;> norm_num
  have hθ : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hmeasH : Measurable (highIndicator τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const
  have hmeasR : Measurable (lowResidual q τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id)
    (((measurable_log.comp (measurable_const.sub (measurable_id.div_const _))).neg).sub_const _)
  have hmH : Measurable H := hmeasH.comp hx.fst
  have hmdH : Measurable dH := Finset.measurable_sum _ fun j _ =>
    hmeasH.comp ((measurable_pi_apply j).comp hx.snd)
  have hmAr : Measurable Ar := Finset.measurable_sum _ fun j _ =>
    hmeasR.comp ((measurable_pi_apply j).comp hx.snd)
  have hmU : MeasurableSet {ω | U ω} := (measurableSet_le hx.fst measurable_const).inter
    ((measurableSet_eq_fun hmdH measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hmAr) measurable_const))
  have hiH : Integrable H ν := box_integrable hmH (B:=1) (Eventually.of_forall fun ω => by
    unfold H highIndicator; split <;> norm_num)
  have hiI : Integrable I ν := box_integrable (measurable_const.ite hmU measurable_const)
    (B:=1) (Eventually.of_forall fun ω => by unfold I; split <;> norm_num)
  have hcharge := h.tail_high_charge rev hr hl hl' hτ hx ha hno hlim
  have hUpper : (∫ ω, (x ω).1*dH ω ∂ν) ≤ 0.01*L d*P := by
    have hcoeff : β*L d+log 2.1 ≤ 0.01*L d := by
      linarith only [mul_le_mul_of_nonneg_right wide.small hL.le,wide.logbig,
        log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2.1)]
    exact (hcharge.1.trans hcharge.2).trans (mul_le_mul_of_nonneg_right hcoeff hP₀)
  have hLower : (0.3*q)*(∫ ω, I ω ∂ν) ≤ (∫ ω, (x ω).1*dH ω ∂ν) := by
    have hbox (z : ℝ) : 0 ≤ highIndicator τ z ∧ highIndicator τ z ≤ 1 := by
      unfold highIndicator
      split <;> norm_num
    have hnn (ω : V → Bool) : 0 ≤ dH ω ∧ dH ω ≤ d := by
      refine ⟨sum_nonneg (fun j _ => (hbox _).1),?_⟩
      simpa [dH] using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hbox ((x ω).2 j)).2)
    have hiR := box_integrable (hx.fst.mul hmdH) (B:=(d:ℝ)) (by
      filter_upwards [ha] with ω hw
      have he := hw.equation hl
      have hθ' : l/(1+l) ≤ 1 := hθ.trans (by norm_num)
      exact ⟨mul_nonneg he.1.le (hnn ω).1,
        (mul_le_of_le_one_left (hnn ω).1 (he.2.1.trans hθ')).trans (hnn ω).2⟩)
    have hh := integral_mono_ae (hiI.const_mul (0.3*q)) hiR (by
      filter_upwards [ha] with ω hw
      by_cases hh : U ω
      · have hu := hw.tail_solo_site wide hl hl' hq hτ ht hh.1 hh.2.1 hh.2.2
        have hsmall : 2*a+2*D+6*L d*D ≤ 0.1 := by
          linarith only [ha',hDa,mul_le_mul_of_nonneg_left hDa hL.le,hLa]
        have hc : 0.3 ≤ 1-l/(1+l)-(2*a+2*D+6*L d*D) := by linarith only [hsmall,hθ]
        change (0.3*q)*I ω ≤ (x ω).1*dH ω
        rw [show I ω = 1 from if_pos hh,show dH ω = 1 from hh.2.1,mul_one,mul_one]
        exact (mul_le_mul_of_nonneg_right hc hq.1.le).trans hu.2
      · change (0.3*q)*I ω ≤ (x ω).1*dH ω
        rw [show I ω = 0 from if_neg hh,mul_zero]
        exact mul_nonneg (hw.equation hl).1.le (hnn ω).1)
    rwa [integral_const_mul] at hh
  have hPzero : P = 0 := by
    by_contra hne
    have hP' : 0 < P := lt_of_le_of_ne hP₀ (fun hh => hne hh.symm)
    have hlD : power d (-β)/2 ≤ l := by
      apply le_of_not_gt
      intro hh
      have hz : H =ᵐ[ν] fun _ => 0 := by
        filter_upwards [ha] with ω hw
        have hp : (x ω).1 ≤ l := (hw.equation hl).2.1.trans
          (div_le_self hl.le (by linarith))
        simp [H,highIndicator,not_lt_of_ge (hp.trans (hh.le.trans hτ))]
      exact hne ((integral_congr_ae hz).trans (by simp))
    have hqL := Field.reference_lower wide hl hl' hq hlD
    have hqL' : 0.9*L d ≤ d*q := by
      linarith only [hqL,mul_le_mul_of_nonneg_right wide.small hL.le,hL]
    have hmass : 0.8*(d:ℝ)*P ≤ ∫ ω, I ω ∂ν := by
      have h₀ : 0.8 ≤ 0.9-a := by linarith only [ha']
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right h₀ (mul_nonneg wide.hp.le hP₀)).trans
        (by simpa only [mul_assoc] using hU)
    have hcost := (mul_le_mul_of_nonneg_left hmass
      (mul_nonneg (by norm_num : 0 ≤ (0.3:ℝ)) hq.1.le)).trans
      (hLower.trans hUpper)
    have hh := mul_le_mul_of_nonneg_right hqL' (show 0 ≤ 0.8*0.3*P by positivity)
    linarith only [hcost,hh,mul_pos hL hP']
  have hHae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun ω => by unfold H highIndicator; split <;> norm_num)) hiH).mp hPzero
  have hqτ := ((Field.reference_scale wide hl hl' hq).2.1).trans hτ
  have hD' : D ≤ 0.01 := hDa.trans (by linarith only [ha'])
  have hq' : q ≤ 0.01 := hqτ.trans (ht.trans hD')
  let e := fun ω => (r ω)^2/lowWeight q τ (x ω).1
  have hem : Measurable e := ((hmeasR.comp hx.fst).pow_const 2).div
    (measurable_const.ite (measurableSet_lt measurable_const hx.fst) (hx.fst.add_const q))
  have heBox : ∀ᵐ ω ∂ν, 0 ≤ e ω ∧ e ω ≤ 8*D := by
    filter_upwards [ha] with ω hw
    let w := lowWeight q τ (x ω).1
    have hctrl := lowWeight_control hq.1 hqτ ht hD' (hw.equation hl).1.le
    exact ⟨div_nonneg (sq_nonneg _) hctrl.1.1,by
      rcases hctrl.1.1.eq_or_lt with hh|hh
      · change (r ω)^2/w ≤ _
        rw [show w = 0 from hh.symm,div_zero]
        exact mul_nonneg (by norm_num) hD₀
      · change (r ω)^2/w ≤ _
        apply (div_le_iff₀ hh).mpr
        have hh' := pow_le_pow_left₀ (abs_nonneg _) hctrl.2 2
        change |r ω|^2 ≤ (2*w)^2 at hh'
        rw [sq_abs] at hh'
        exact hh'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hctrl.1.2 hctrl.1.1])⟩
  have heI := box_integrable hem heBox
  have hE₀ : E = 0 := by
    have hE' : E ≤ 0 := by simpa only [hPzero,mul_zero] using hE
    exact le_antisymm hE' (integral_nonneg_of_ae (heBox.mono fun _ hw => hw.1))
  have heae := (integral_eq_zero_iff_of_nonneg_ae (heBox.mono fun _ h => h.1) heI).mp hE₀
  refine ⟨hPzero,?_⟩
  filter_upwards [ha,hHae,heae] with ω hw hhigh hz
  have he := hw.equation hl
  have hnot : ¬ τ < (x ω).1 := by
    intro hh
    change H ω = 0 at hhigh
    simp [H,highIndicator,hh] at hhigh
  have hh : Field.phi q (x ω).1-Field.phi q q = 0 := by
    change e ω = 0 at hz
    have hpos : 0 < (x ω).1+q := add_pos he.1 hq.1
    simp only [e,r,lowResidual,lowWeight,if_neg hnot,div_eq_zero_iff,hpos.ne',or_false,
      pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] at hz
    exact hz
  have hrad := (Field.radial hl hq.1 hq' he.1 ((le_of_not_gt hnot).trans (ht.trans hD'))).1
  rw [hh,abs_zero] at hrad
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hrad (abs_nonneg _)))

/-- Exact rigidity of the root posterior in the small-high-set branch of
the frozen argument, with the finite Friedman event as in the paper. -/
def TailSmallRigidity : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
    {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
    {c : ∀ k, RandomCover N v (F k) (s k)}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    {l β q τ : ℝ} {R : ℕ → ℕ} {x : (V → Bool) → Star d},
    CoverLimit N v c ν id →
    (∀ w j, ∃ k, N (N w j) k = w) →
    Field.Wide d β → 0 < l → l ≤ 1.05 →
    Field.Reference d l q → power d (-β)/2 ≤ τ → τ ≤ power d (-β) →
    (∀ᶠ k in atTop, 0 < n k) →
    (∀ᶠ k in atTop, CriticalCut 1000 (Field.gamma d β) d (F k)) →
    (∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d) →
    (∀ᶠ k in atTop, UniqueExpansion (β/100) d (n k) (F k)) →
    (∀ᶠ k in atTop, ∀ y : Fin (n k) → ℝ,
      (∑ i, ((∑ j, if (F k).Adj i j then y j else 0)-(d:ℝ)*((∑ j, y j)/(n k:ℝ)))^2)
        ≤ 9*(d:ℝ)*(∑ j, (y j)^2)) →
    Measurable x → (∀ᵐ ω ∂ν, Aligned l (x ω)) → (∀ᵐ ω ∂ν, Nonatom τ (x ω)) →
    (∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω))) →
    (d:ℝ)*(∫ ω, lower τ (x ω).1 ∂ν) ≤ 2*L d →
    (d:ℝ)*(∫ ω, highIndicator τ (x ω).1 ∂ν) ≤ 2*y d β →
    (∫ ω, highIndicator τ (x ω).1 ∂ν) = 0 ∧ ∀ᵐ ω ∂ν, (x ω).1 = q

theorem tail_small_rigidity_proved : TailSmallRigidity := by
  intro V d N v n F s c ν hν l β q τ R x h rev wide hl hl' hq hτ hτ' hn hc hreg he
    hF hx ha hno hlim hM hP
  have hh := tail_residual_estimates_proved h rev wide hl hl' hq hτ hτ' hn hc hreg he
    hx ha hno hlim hM
  have hgood := (hh.2.2.2 hF).2.2.2 hP
  have hgood' : (0.9-power d (-(β/1000)))*(d:ℝ)*(∫ ω, highIndicator τ (x ω).1 ∂ν) ≤
      (∫ ω, if (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1 ∧
          |∑ j, lowResidual q τ ((x ω).2 j)| ≤ 2*power d (-(β/1000)) then (1:ℝ) else 0 ∂ν) := by
    have heq : (∫ ω, if ((x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1) ∧
          |∑ j, lowResidual q τ ((x ω).2 j)| ≤ 2*power d (-(β/1000)) then (1:ℝ) else 0 ∂ν) =
        (∫ ω, if (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1 ∧
          |∑ j, lowResidual q τ ((x ω).2 j)| ≤ 2*power d (-(β/1000)) then (1:ℝ) else 0 ∂ν) :=
      integral_congr_ae (Eventually.of_forall fun _ => by simp only [and_assoc])
    exact hgood.trans_eq heq
  exact h.tail_reference_of_concentration rev wide hl hl' hq hτ hτ' hx ha hno hlim hh.2.1 hgood'

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_high_charge
#print axioms Transition.Band.CoverLimit.tail_reference_of_concentration
#print axioms Transition.Band.tail_small_rigidity_proved
