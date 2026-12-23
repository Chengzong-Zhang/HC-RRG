import Transition.GeometryVacancyFieldTailDefect
import Transition.GeometryVacancyFieldTailStationary

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real Finset Field
open scoped Topology

/-- The two parts of the difference from the homogeneous branch field. -/
def lowResidual (a τ p : ℝ) := if τ < p then 0 else phi a p - phi a a

def highResidual (a τ p : ℝ) := if τ < p then phi a p - phi a a else 0

def highIndicator (τ p : ℝ) : ℝ := if τ < p then 1 else 0

private theorem phi_unit (a p : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 0.01)
    (hp : 0 ≤ p) (hp' : p ≤ 0.514) : 0 ≤ phi a p ∧ phi a p ≤ 2 := by
  have hp₁ := phi_lower ha hp (by linarith)
  have hp₂ := (phi_order ha ha' le_rfl hp hp').2
  simp only [phi,zero_div,sub_zero,log_one,neg_zero,sub_zero] at hp₂
  have hdiv : p/(1-a-p) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact ⟨hp.trans hp₁,hp₂.trans hdiv⟩

private theorem residual_bounds {a τ p : ℝ} (ha : 0 < a) (ha' : a ≤ 0.01)
    (hτ : a ≤ τ) (hp : 0 < p) (hp' : p ≤ 0.514) :
    |lowResidual a τ p| ≤ 2 ∧
      0 ≤ highResidual a τ p ∧ highResidual a τ p ≤ 2*highIndicator τ p := by
  have hv := phi_unit a a ha.le ha' ha.le (ha'.trans (by norm_num))
  have hx := phi_unit a p ha.le ha' hp.le hp'
  by_cases h : τ < p
  · have hh := (phi_order ha.le ha' ha.le (hτ.trans h.le) hp').1
    simp only [lowResidual,highResidual,highIndicator,if_pos h,abs_zero,mul_one]
    exact ⟨by norm_num,by linarith,by linarith⟩
  · simp only [lowResidual,highResidual,highIndicator,if_neg h,mul_zero]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,le_rfl,le_rfl⟩

private theorem measurable_lowResidual (a τ : ℝ) : Measurable (lowResidual a τ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    ((measurable_log.comp (measurable_const.sub (measurable_id.div_const _))).neg.sub measurable_const)

private theorem measurable_highResidual (a τ : ℝ) : Measurable (highResidual a τ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_log.comp (measurable_const.sub (measurable_id.div_const _))).neg.sub measurable_const)
    measurable_const

private theorem measurable_highIndicator (τ : ℝ) : Measurable (highIndicator τ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

/-- Integrating the signed local comparison yields both inequalities of
`cr:defect`. The only averaging identity involved is the neighbor count. -/
theorem integrated_defect {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {d : ℕ} {l a τ : ℝ} {x : Ω → Star d} (hx : Measurable x)
    (he : ∀ᵐ ω ∂ν, Aligned l (x ω)) (hl : 0 < l) (hl' : l ≤ 1.05)
    (ha : Reference d l a) (hτ : a ≤ τ) (hτ' : τ ≤ 0.01) (hz : z l a ≤ 5*L d)
    (hstation : (∫ ω, starDrift (highIndicator τ) (x ω) ∂ν) = 0) :
    let r := fun ω => lowResidual a τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual a τ ((x ω).2 j)
    let Ab := fun ω => ∑ j, highResidual a τ ((x ω).2 j)
    let D := ∫ ω, |r ω| * |z l (x ω).1-z l a| ∂ν
    D ≤ -(∫ ω, r ω*Ar ω ∂ν) - (∫ ω, r ω*Ab ω ∂ν) ∧
      -(∫ ω, r ω*Ar ω ∂ν) - (∫ ω, r ω*Ab ω ∂ν) ≤
        -(∫ ω, r ω*Ar ω ∂ν) + 10*L d*(∫ ω, highIndicator τ (x ω).1 ∂ν) := by
  intro r Ar Ab D
  let AH := fun ω => ∑ j, highIndicator τ ((x ω).2 j)
  let H := fun ω => highIndicator τ (x ω).1
  let v := phi a a
  have ha' := hτ.trans hτ'
  have hv : 0 ≤ v := ha.1.le.trans (phi_diag ha.1.le ha').1
  have hB (ω : Ω) (hω : Aligned l (x ω)) :
      |r ω| ≤ 2 ∧ |Ar ω| ≤ 2*d ∧ 0 ≤ Ab ω ∧ Ab ω ≤ 2*AH ω := by
    have e := hω.equation hl
    have hθ : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hb (j : Fin d) := residual_bounds ha.1 ha' hτ (e.2.2.1 j).1
      ((e.2.2.1 j).2.1.trans hθ)
    refine ⟨(residual_bounds ha.1 ha' hτ e.1 (e.2.1.trans hθ)).1,?_,?_,?_⟩
    · exact (abs_sum_le_sum_abs _ _).trans (by
        simpa [sum_const,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
          sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hb j).1))
    · exact sum_nonneg (fun j _ => (hb j).2.1)
    · change Ab ω ≤ 2*(∑ j, highIndicator τ ((x ω).2 j))
      rw [mul_sum]
      exact sum_le_sum (fun j _ => (hb j).2.2)
  have hI : ∀ z, 0 ≤ highIndicator τ z ∧ highIndicator τ z ≤ 1 := by
    intro q
    by_cases hq : τ < q <;> simp [highIndicator,hq]
  have hAH (ω : Ω) : 0 ≤ AH ω ∧ AH ω ≤ d := by
    refine ⟨sum_nonneg (fun j _ => (hI _).1),?_⟩
    simpa using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hI ((x ω).2 j)).2)
  have hm (j : Fin d) : Measurable (fun ω => (x ω).2 j) := (measurable_pi_apply j).comp hx.snd
  have hHm : Measurable H := (measurable_highIndicator τ).comp hx.fst
  have hAHm : Measurable AH := Finset.measurable_sum _ fun j _ => (measurable_highIndicator τ).comp (hm j)
  have hHi : Integrable H ν := (integrable_const (μ:=ν) (1:ℝ)).mono' hHm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hI _).1]; exact (hI _).2)
  have hAHi : Integrable AH ν := (integrable_const (μ:=ν) (d:ℝ)).mono' hAHm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hAH ω).1]; exact (hAH ω).2)
  have hstat : (∫ ω, AH ω ∂ν) = d*(∫ ω, H ω ∂ν) := by
    change (∫ ω, AH ω - d*H ω ∂ν) = 0 at hstation
    rw [integral_sub hAHi (hHi.const_mul _),integral_const_mul,sub_eq_zero] at hstation
    exact hstation
  have hrm : Measurable r := (measurable_lowResidual a τ).comp hx.fst
  have hArm : Measurable Ar := Finset.measurable_sum _ fun j _ => (measurable_lowResidual a τ).comp (hm j)
  have hAbm : Measurable Ab := Finset.measurable_sum _ fun j _ => (measurable_highResidual a τ).comp (hm j)
  have hAr : Integrable (fun ω => r ω * Ar ω) ν := by
    refine (integrable_const (μ:=ν) (4*d:ℝ)).mono' (hrm.mul hArm).aestronglyMeasurable ?_
    filter_upwards [he] with ω hw
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hB ω hw).1 (hB ω hw).2.1 (abs_nonneg _) (by norm_num)).trans (by ring_nf; rfl)
  have hAb : Integrable (fun ω => r ω * Ab ω) ν := by
    refine (integrable_const (μ:=ν) (4*d:ℝ)).mono' (hrm.mul hAbm).aestronglyMeasurable ?_
    filter_upwards [he] with ω hw
    have hω := hB ω hw
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hω.2.2.1]
    have hb := hω.2.2.2.trans (mul_le_mul_of_nonneg_left (hAH ω).2 (by norm_num))
    exact (mul_le_mul hω.1 hb hω.2.2.1 (by norm_num)).trans (by ring_nf; rfl)
  have hright : Integrable (fun ω => -(r ω*Ar ω)-r ω*Ab ω) ν := hAr.neg.sub hAb
  have hdef (ω : Ω) (hw : Aligned l (x ω)) := hw.signed_defect hl hl' ha ha' hτ hτ'
  have hmz : Measurable (fun ω => z l (x ω).1) := by
    unfold z
    exact measurable_log.comp ((measurable_const.mul (measurable_const.sub hx.fst)).div hx.fst)
  have hD : Integrable (fun ω => |r ω| * |z l (x ω).1-z l a|) ν := by
    have hmeas : AEStronglyMeasurable (fun ω => |r ω| * |z l (x ω).1-z l a|) ν := by
      simpa only [Real.norm_eq_abs] using
        (hrm.norm.mul (hmz.sub measurable_const).norm).aestronglyMeasurable
    refine hright.mono' hmeas ?_
    filter_upwards [he] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact (hdef ω hw).1
  have hpoint : (fun ω => |r ω| * |z l (x ω).1-z l a|) ≤ᵐ[ν]
      (fun ω => -(r ω*Ar ω)-r ω*Ab ω) := he.mono (fun ω hw => (hdef ω hw).1)
  have hright' : Integrable (fun ω => -(r ω*Ar ω)+v*(2*AH ω)) ν :=
    hAr.neg.add ((hAHi.const_mul 2).const_mul v)
  have hpoint' : (fun ω => -(r ω*Ar ω)-r ω*Ab ω) ≤ᵐ[ν]
      (fun ω => -(r ω*Ar ω)+v*(2*AH ω)) := by
    filter_upwards [he] with ω hw
    exact (hdef ω hw).2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hB ω hw).2.2.2 hv) _)
  have first := integral_mono_ae hD hright hpoint
  have second := integral_mono_ae hright hright' hpoint'
  have hmid : (∫ ω, -(r ω*Ar ω)-r ω*Ab ω ∂ν) =
      -(∫ ω, r ω*Ar ω ∂ν)-(∫ ω, r ω*Ab ω ∂ν) := by
    simpa only [Pi.neg_apply,integral_neg] using integral_sub hAr.neg hAb
  rw [hmid] at first second
  have hud : (∫ ω, -(r ω*Ar ω)+v*(2*AH ω) ∂ν) =
      -(∫ ω, r ω*Ar ω ∂ν)+v*(2*((d:ℝ)*(∫ ω, H ω ∂ν))) := by
    simpa only [Pi.neg_apply,integral_neg,integral_const_mul,hstat] using
      integral_add hAr.neg ((hAHi.const_mul 2).const_mul v)
  rw [hud] at second
  have hprod : v*(2*((d:ℝ)*(∫ ω, H ω ∂ν))) ≤ 10*L d*(∫ ω, H ω ∂ν) := by
    have hh : 0 ≤ ∫ ω, H ω ∂ν := integral_nonneg fun ω => (hI ((x ω).1)).1
    rw [ha.2.2] at hz
    change (d:ℝ)*v ≤ 5*L d at hz
    linarith only [mul_le_mul_of_nonneg_right hz hh]
  exact ⟨first,second.trans (add_le_add_left hprod _)⟩

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {a : Forward N} {l : ℝ} {hl : 0 ≤ l} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, P8Hardcore.Graph (m k)} {σ : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (σ k)}

/-- The signed defect estimate of §6 is an expectation under the original
spin law. Empirical convergence supplies the required neighbor identity. -/
theorem GibbsBalls.empirical_tail_defect (h : GibbsBalls a ν l hl)
    (hc : CoverLimit N v c ν id) (hreg : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (hd : 0 < d) (hp : 0 < l) (hl' : l ≤ 1.05)
    {q τ : ℝ} (hq : Reference d l q) (hτ : q ≤ τ) (hτ' : τ ≤ 0.01) (hz : z l q ≤ 5*L d) :
    ∃ x : (V → Bool) → Star d, (∀ i : Option (Fin d), TailPosterior N ν (site N v i)
      (fun ω => coord (x ω) i)) ∧
      let r := fun ω => lowResidual q τ (x ω).1
      let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
      let Ab := fun ω => ∑ j, highResidual q τ ((x ω).2 j)
      let D := ∫ ω, |r ω| * |z l (x ω).1-z l q| ∂ν
      D ≤ -(∫ ω, r ω*Ar ω ∂ν) - (∫ ω, r ω*Ab ω ∂ν) ∧
        -(∫ ω, r ω*Ar ω ∂ν) - (∫ ω, r ω*Ab ω ∂ν) ≤
          -(∫ ω, r ω*Ar ω ∂ν) + 10*L d*(∫ ω, highIndicator τ (x ω).1 ∂ν) := by
  let b := h.balls v
  obtain ⟨x,φ,_,hφ,ht⟩ := b.shell.subsequence
  let y := posteriorStar N v l φ
  have hu (i : Option (Fin d)) := h.tail_coord v i hφ (ht.mono fun _ hw => hw.1)
  have he : ∀ᵐ ω ∂ν, y ω = x ω := by
    filter_upwards [ae_all_iff.mpr (fun i => (hu i).2)] with ω hw
    exact Prod.ext (hw none) (funext fun j => hw (some j))
  have hy : ∀ᵐ ω ∂ν, Aligned l (y ω) := by
    filter_upwards [he,ht] with ω hω hw
    rw [hω]
    exact (aligned_closed d l).mem_of_tendsto hw.2
      (Eventually.of_forall fun k => b.aligned hd hp (φ k) ω)
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (y ω)) := by
    filter_upwards [he,ht] with ω hω hw
    rw [hω]
    exact hw.1.congr (fun k => h.field v (φ k) ω)
  have hm (i : Option (Fin d)) : Measurable (tailField N (site N v i) l φ) :=
    ((hu i).1.1 0).mono (outside_sub _) le_rfl
  have hmy : Measurable y := (hm none).prodMk (measurable_pi_lambda _ (fun j => hm (some j)))
  have hs := hc.tail_count a.rev hreg hmy hlim (hq.1.trans_le hτ)
  refine ⟨y,?_,integrated_defect hmy hy hp hl' hq hτ hτ' hz hs⟩
  intro i
  cases i with
  | none => exact (hu none).1
  | some j => exact (hu (some j)).1

end
end Transition.Band
#print axioms Transition.Band.integrated_defect
#print axioms Transition.Band.GibbsBalls.empirical_tail_defect
