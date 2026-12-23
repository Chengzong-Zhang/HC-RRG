import Transition.GeometryVacancyFieldTailEnergy
import Transition.GeometryVacancyFieldReferenceBounds

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Field Vacancy
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

private theorem bounded_integrable {f : (V → Bool) → ℝ} {B : ℝ} (hf : Measurable f)
    (h : ∀ᵐ ω ∂ν, 0 ≤ f ω ∧ f ω ≤ B) : Integrable f ν := by
  apply (integrable_const B).mono' hf.aestronglyMeasurable
  exact h.mono fun _ hh => by simpa [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2

set_option maxHeartbeats 900000 in
/-- Integrated radial energy on the actual Gibbs tail, with no finite
equation-error term. The first conclusion is the quantitative absorption
estimate and the second is the energy bound in the frozen proof. -/
theorem CoverLimit.tail_radial_energy (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l β q τ : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (wide : Wide d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hq : Reference d l q) (hτ : power d (-β)/2 ≤ τ) (ht : τ ≤ power d (-β))
    (hc : ∀ᶠ k in atTop, CriticalCut 1000 (gamma d β) d (F k))
    (hreg : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (hx : Measurable x) (ha : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hno : ∀ᵐ ω ∂ν, Nonatom τ (x ω))
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)))
    (hM : (d:ℝ)*(∫ ω, lower τ (x ω).1 ∂ν) ≤ 2*L d) :
    let r := fun ω => lowResidual q τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
    let E := ∫ ω, (r ω)^2/lowWeight q τ (x ω).1 ∂ν
    let D := ∫ ω, |r ω| * |z l (x ω).1-z l q| ∂ν
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    Neg.neg (∫ ω, r ω*Ar ω ∂ν) ≤ 120152*gamma d β*L d*D ∧ E ≤ 100*L d*P := by
  intro r Ar E D P
  let w := fun ω => lowWeight q τ (x ω).1
  let Aw := fun ω => ∑ j, lowWeight q τ ((x ω).2 j)
  let e := fun ω => (r ω)^2/w ω
  let Δ := fun ω => |z l (x ω).1-z l q|
  let W := (d:ℝ)*(∫ ω, w ω ∂ν)
  let K := 2*power d (-β)
  let c₀ := l/(l+(1+l)^d)
  let U := log (l/c₀)+|z l q|
  have hL : 0 < L d := by linarith [wide.hL]
  have hγ := (gamma_small wide).1
  have hscale := reference_scale wide hl hl' hq
  have hqt := hscale.2.1.trans hτ
  have hsmall : power d (-β) ≤ 0.01 := by
    have hh : power d (-β) ≤ tiny d β :=
      rpow_le_rpow_of_exponent_le wide.toReady.one (by linarith [wide.pos])
    linarith only [hh,wide.negligible]
  have hτ' := ht.trans hsmall
  have hq' := hqt.trans hτ'
  have hz0 : z l q ≤ 5*L d := hscale.2.2.trans (by linarith)
  have hθ : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hmeas₀ : Measurable (lowWeight q τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id) (measurable_id.add_const q)
  have hres₀ : Measurable (lowResidual q τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id)
    (((measurable_log.comp (measurable_const.sub (measurable_id.div_const _))).neg).sub_const _)
  have hwm : Measurable w := hmeas₀.comp hx.fst
  have hrm : Measurable r := hres₀.comp hx.fst
  have hAw : Measurable Aw := Finset.measurable_sum _ fun j _ =>
    hmeas₀.comp ((measurable_pi_apply j).comp hx.snd)
  have hemeas : Measurable e := (hrm.pow_const 2).div hwm
  have hdmeas : Measurable Δ := continuous_abs.measurable.comp ((measurable_log.comp
    ((measurable_const.mul (measurable_const.sub hx.fst)).div hx.fst)).sub_const _)
  have hlmeas : Measurable (fun ω => lower τ (x ω).1) :=
    measurable_const.ite (measurableSet_lt measurable_const hx.fst) hx.fst
  have hlc : 0 < c₀ := by unfold c₀; positivity
  have hlocal : ∀ᵐ ω ∂ν,
      (0 ≤ w ω ∧ w ω ≤ K) ∧ |r ω| ≤ 2*w ω ∧
      (0 ≤ Aw ω ∧ Aw ω ≤ d*K) ∧ Aw ω ≤ 3*L d+Δ ω ∧
      0 ≤ Δ ω ∧ Δ ω ≤ U ∧ e ω ≤ 2*|r ω| * Δ ω ∧
      w ω ≤ lower τ (x ω).1+q ∧ 0 ≤ lower τ (x ω).1 ∧ lower τ (x ω).1 ≤ 1 := by
    filter_upwards [ha] with ω hw
    have he := hw.equation hl
    have hbox (z : ℝ) (hz : 0 ≤ z) : 0 ≤ lowWeight q τ z ∧ lowWeight q τ z ≤ K := by
      unfold lowWeight
      split
      · exact ⟨le_rfl,by unfold K power; positivity⟩
      · rename_i hi
        exact ⟨add_nonneg hz hq.1.le,by unfold K; linarith only [(le_of_not_gt hi).trans ht,hqt,ht]⟩
    have hob (j : Fin d) := hbox ((x ω).2 j) (he.2.2.1 j).1.le
    have hobb : Aw ω ≤ d*K := by
      simpa [Aw] using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hob j).2)
    have hrow : Aw ω ≤ z l (x ω).1+(d:ℝ)*q := by
      rw [he.2.2.2]
      have hh (j : Fin d) : lowWeight q τ ((x ω).2 j) ≤ phi (x ω).1 ((x ω).2 j)+q := by
        have hj := he.2.2.1 j
        have hh := phi_lower he.1.le hj.1.le hj.2.2
        unfold lowWeight
        split <;> linarith only [hh,hj.1,hq.1]
      exact (sum_le_sum (s:=univ) (fun j _ => hh j)).trans_eq (by simp [sum_add_distrib])
    have hdel₁ : z l (x ω).1 ≤ z l q+Δ ω := by
      linarith only [le_abs_self (z l (x ω).1-z l q)]
    have hrow' : Aw ω ≤ 3*L d+Δ ω := by linarith only [hrow,hdel₁,hscale.1,hscale.2.2,hL]
    have hzn : 0 ≤ z l (x ω).1 := by
      rw [he.2.2.2]
      exact sum_nonneg fun j _ =>
        (he.2.2.1 j).1.le.trans (phi_lower he.1.le (he.2.2.1 j).1.le (he.2.2.1 j).2.2)
    have hzu : z l (x ω).1 ≤ log (l/c₀) := by
      unfold z
      have hs : 0 < 1-(x ω).1 := sub_pos.mpr (he.2.1.trans_lt hθ)
      exact log_le_log (div_pos (mul_pos hl hs) he.1) ((div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hl.le (by linarith [he.1])) he.1.le).trans
        (div_le_div_of_nonneg_left hl.le hlc hw.1))
    have hdel : Δ ω ≤ U := by
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hzn]; exact add_le_add_right hzu _)
    refine ⟨hbox _ he.1.le,?_,⟨sum_nonneg (fun j _ => (hob j).1),hobb⟩,hrow',
      abs_nonneg _,hdel,?_,?_⟩
    · by_cases hh : τ < (x ω).1
      · simp [r,w,lowWeight,lowResidual,hh]
      · have hb := (radial hl hq.1 hq' he.1 ((le_of_not_gt hh).trans hτ')).2.1
        simpa [r,w,lowWeight,lowResidual,hh] using hb
    · by_cases hh : τ < (x ω).1
      · simp [r,w,e,lowWeight,lowResidual,hh]
      · have hb := (radial hl hq.1 hq' he.1 ((le_of_not_gt hh).trans hτ')).2.2.1
        simpa [r,w,e,Δ,lowWeight,lowResidual,hh] using hb
    · by_cases hh : τ < (x ω).1
      · simp [w,lower,lowWeight,hh,hq.1.le]
      · simp [w,lower,lowWeight,hh,he.1.le,he.2.1.trans hθ.le]
  have hwI := bounded_integrable hwm (hlocal.mono fun _ h => h.1)
  have hiL := bounded_integrable hlmeas (hlocal.mono fun _ h => h.2.2.2.2.2.2.2.2)
  have hEbox : ∀ᵐ ω ∂ν, 0 ≤ e ω ∧ e ω ≤ 4*K ∧ e ω ≤ 2*|r ω| := by
    filter_upwards [hlocal] with ω hw
    have he₀ : 0 ≤ e ω := div_nonneg (sq_nonneg _) hw.1.1
    have he₁ : e ω ≤ 2*|r ω| := by
      rcases hw.1.1.eq_or_lt with h|h
      · simp [e,← h,abs_nonneg]
      · apply (div_le_iff₀ h).mpr
        have hmul := mul_le_mul_of_nonneg_left hw.2.1 (abs_nonneg (r ω))
        rw [← sq,sq_abs] at hmul
        exact hmul.trans_eq (by ring)
    exact ⟨he₀,he₁.trans (by linarith only [hw.2.1,hw.1.2]),he₁⟩
  have heI := bounded_integrable hemeas (hEbox.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hDbox : ∀ᵐ ω ∂ν, 0 ≤ |r ω| * Δ ω ∧ |r ω| * Δ ω ≤ (2*K)*U := by
    filter_upwards [hlocal] with ω hw
    exact ⟨mul_nonneg (abs_nonneg _) hw.2.2.2.2.1,
      mul_le_mul ((hw.2.1).trans (by linarith only [hw.1.2])) hw.2.2.2.2.2.1
        hw.2.2.2.2.1 (by unfold K power; positivity)⟩
  have hDI : Integrable (fun ω => |r ω| * Δ ω) ν :=
    bounded_integrable ((continuous_abs.measurable.comp hrm).mul hdmeas) hDbox
  have hFbox : ∀ᵐ ω ∂ν, 0 ≤ e ω*Aw ω ∧ e ω*Aw ω ≤ (4*K)*(d*K) := by
    filter_upwards [hlocal,hEbox] with ω hw he
    exact ⟨mul_nonneg he.1 hw.2.2.1.1,mul_le_mul he.2.1 hw.2.2.1.2 hw.2.2.1.1
      (by unfold K power; positivity)⟩
  have hFI := bounded_integrable (hemeas.mul hAw) hFbox
  have hW' : W ≤ 4*L d := by
    have hb := integral_mono_ae hwI (hiL.add (integrable_const q)) (hlocal.mono fun _ h => h.2.2.2.2.2.2.2.1)
    change (∫ ω, w ω ∂ν) ≤ ∫ ω, lower τ (x ω).1+q ∂ν at hb
    rw [integral_add hiL (integrable_const q)] at hb
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hb
    have hh := mul_le_mul_of_nonneg_left hb wide.hp.le
    change W ≤ (d:ℝ)*((∫ ω, lower τ (x ω).1 ∂ν)+q) at hh
    linarith only [hh,hM,hscale.1,hL]
  have hFar : (∫ ω, e ω*Aw ω ∂ν) ≤ 3*L d*E+2*D := by
    have hb := integral_mono_ae hFI ((heI.const_mul (3*L d)).add (hDI.const_mul 2)) (by
      filter_upwards [hlocal,hEbox] with ω hw he
      have ha := mul_le_mul_of_nonneg_left hw.2.2.2.1 he.1
      have hb := mul_le_mul_of_nonneg_right he.2.2 hw.2.2.2.2.1
      dsimp only [Pi.add_apply]
      linarith only [ha,hb])
    change (∫ ω, e ω*Aw ω ∂ν) ≤ ∫ ω, (3*L d)*e ω+2*(|r ω| * Δ ω) ∂ν at hb
    rw [integral_add (heI.const_mul _) (hDI.const_mul _),integral_const_mul,integral_const_mul] at hb
    exact hb
  have hE₀ : 0 ≤ E := integral_nonneg_of_ae (hEbox.mono fun _ h => h.1)
  have hD₂ : E ≤ 2*D := by
    have hb := integral_mono_ae heI (hDI.const_mul 2) (hlocal.mono fun _ h => by
      change e _ ≤ 2*(|r _| * Δ _)
      rw [← mul_assoc]
      exact h.2.2.2.2.2.2.1)
    rwa [integral_const_mul] at hb
  have hcost : gamma d β*W+2000*L d*(gamma d β)⁻¹*K/(gamma d β*gamma d β) ≤
      4004*gamma d β*L d := by
    have hk : power d (-β) = (gamma d β)^4 := by
      unfold gamma power
      rw [← rpow_mul_natCast wide.hp.le]
      congr 1
      norm_num
    unfold K
    rw [hk]
    have he : 2000*L d*(gamma d β)⁻¹*(2*gamma d β^4)/(gamma d β*gamma d β) =
        4000*gamma d β*L d := by field_simp; ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hW' hγ.le]
  have hc' := h.tail_residual_centered rev wide hl hq.1 hqt ht hc ha hno hlim
  change -(∫ ω, r ω*Ar ω ∂ν) ≤
    15*(gamma d β*W+2000*L d*(gamma d β)⁻¹*K/(gamma d β*gamma d β))*E +
      2*gamma d β*((∫ ω, e ω*Aw ω ∂ν)+W*E) at hc'
  have henergy : -(∫ ω, r ω*Ar ω ∂ν) ≤
      15*(4004*gamma d β*L d)*E+2*gamma d β*(7*L d*E+2*D) := by
    have hcost' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by norm_num : 0 ≤ (15:ℝ))) hE₀
    have hfe := mul_le_mul_of_nonneg_left (add_le_add hFar (mul_le_mul_of_nonneg_right hW' hE₀))
      (by positivity : 0 ≤ 2*gamma d β)
    exact hc'.trans (by linarith only [hcost',hfe])
  have hdef := integrated_defect hx ha hl hl' hq hqt hτ' hz0
    (h.tail_count rev hreg hx hlim (hq.1.trans_le hqt))
  have hdef' : D ≤ -(∫ ω, r ω*Ar ω ∂ν)+10*L d*P := hdef.1.trans hdef.2
  have hP : 0 ≤ P := integral_nonneg (fun ω => by unfold highIndicator; split <;> norm_num)
  refine ⟨?_,absorption wide hE₀ hD₂ hP henergy hdef'⟩
  have h0 := mul_le_mul_of_nonneg_left hD₂
    (by positivity : 0 ≤ 15*(4004*gamma d β*L d))
  have h1 := mul_le_mul_of_nonneg_left hD₂ (by positivity : 0 ≤ 7*L d)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 (2*D))
    (by positivity : 0 ≤ 2*gamma d β)
  have hD₀ : 0 ≤ D := by linarith only [hE₀,hD₂]
  have h3 := mul_le_mul_of_nonneg_left wide.hL (mul_nonneg hγ.le hD₀)
  linarith only [henergy,h0,h2,h3]

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_radial_energy
