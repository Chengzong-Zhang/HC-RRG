import Transition.GeometryVacancyFieldTailEnergy
import Transition.Inputs

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

private theorem integral_bounded {f : (V → Bool) → ℝ} {B : ℝ} (hf : Measurable f)
    (h : ∀ᵐ ω ∂ν, |f ω| ≤ B) : Integrable f ν :=
  (integrable_const B).mono' hf.aestronglyMeasurable (h.mono fun _ hw => by rwa [Real.norm_eq_abs])

set_option maxHeartbeats 800000 in
/-- The exact centered-adjacency L² estimate on a given actual tail.
The finite premise is the graph event in the Friedman specification. -/
theorem CoverLimit.tail_centered_variance (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (hx : Measurable x) (hn : ∀ᶠ k in atTop, 0 < n k)
    (hs : ∀ᶠ k in atTop, ∀ y : Fin (n k) → ℝ,
      (∑ i, ((∑ j, if (F k).Adj i j then y j else 0)-(d:ℝ)*((∑ j, y j)/(n k:ℝ)))^2)
        ≤ 9*(d:ℝ)*(∑ j, (y j)^2))
    (f : ℝ → ℝ) (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ p, |f p| ≤ K)
    (hlim : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun k => f (coord (msgStar N v ω l (R k)) i)) atTop (𝓝 (f (coord (x ω) i)))) :
    let r := fun ω => f (x ω).1
    let Ar := fun ω => ∑ j, f ((x ω).2 j)
    let C := (d:ℝ)*(∫ ω, r ω ∂ν)
    (∫ ω, (Ar ω-C)^2 ∂ν) ≤ 9*(d:ℝ)*(∫ ω, (r ω)^2 ∂ν) := by
  intro r Ar C
  obtain ⟨φ,hφ,hdiag⟩ := h.tail_aggregate_diagonal rev (l:=l) (R:=R) (x:=x)
  let p := fun k => fieldMsg (F (φ k)) (s (φ k)) l (R k)
  let u := fun k => f ∘ p k
  let U := fun k => Field.row (F (φ k)) (u k)
  let A := fun k => (d:ℝ)*rateAvg (u k)
  have hB (z : Star d) : |∑ j, f (z.2 j)| ≤ (d:ℝ)*K := by
    exact (abs_sum_le_sum_abs _ _).trans (by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => hb (z.2 j))))
  have hlimA : Tendsto A atTop (𝓝 C) :=
    (hdiag f (fun _ => 0) (fun z _ => z) K hK (fun x => hb _)
      (hlim.mono fun _ hω => hω none)).const_mul (d:ℝ)
  have hlimU : Tendsto (fun k => rateAvg (U k)) atTop (𝓝 (∫ ω, Ar ω ∂ν)) := by
    exact hdiag (fun _ => 0) f (fun _ z => z) ((d:ℝ)*K) (by positivity) hB
      (hlim.mono fun _ hω => tendsto_finset_sum _ fun j _ => hω (some j))
  have hlimU2 : Tendsto (fun k => rateAvg (fun i => (U k i)^2)) atTop
      (𝓝 (∫ ω, (Ar ω)^2 ∂ν)) := by
    refine hdiag (fun _ => 0) f (fun _ z => z^2) (((d:ℝ)*K)^2) (sq_nonneg _) ?_ ?_
    · intro z
      change |(∑ j, f (z.2 j))^2| ≤ ((d:ℝ)*K)^2
      rw [abs_of_nonneg (sq_nonneg (∑ j, f (z.2 j)))]
      simpa only [sq_abs] using
        (pow_le_pow_left₀ (abs_nonneg _) (hB z) 2)
    · exact hlim.mono fun _ hω => (tendsto_finset_sum _ fun j _ => hω (some j)).pow 2
  have hlimr2 : Tendsto (fun k => rateAvg (fun i => (u k i)^2)) atTop
      (𝓝 (∫ ω, (r ω)^2 ∂ν)) := by
    refine hdiag f (fun _ => 0) (fun z _ => z^2) (K^2) (sq_nonneg _) ?_ ?_
    · intro z
      change |(f z.1)^2| ≤ K^2
      rw [abs_of_nonneg (sq_nonneg (f z.1))]
      simpa only [sq_abs] using
        (pow_le_pow_left₀ (abs_nonneg _) (hb z.1) 2)
    · exact hlim.mono fun _ hω => (hω none).pow 2
  have hfineq : ∀ᶠ k in atTop,
      rateAvg (fun i => (U k i)^2)-2*A k*rateAvg (U k)+(A k)^2 ≤
        9*(d:ℝ)*rateAvg (fun i => (u k i)^2) := by
    filter_upwards [hφ.eventually hs,hφ.eventually hn] with k hk hn
    have he (i : Fin (n (φ k))) : (∑ j, if (F (φ k)).Adj i j then u k j else 0) = U k i := by
      simp only [U,Field.row,Field.neighbors,← sum_filter]
    have hb := hk (u k)
    simp_rw [he] at hb
    have hb₁ := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (n (φ k)) : (0:ℝ) ≤ _)
    have hb₂ : rateAvg (fun i => (U k i-A k)^2) ≤ 9*(d:ℝ)*rateAvg (fun i => (u k i)^2) := by
      unfold rateAvg
      rw [← mul_div_assoc]
      exact hb₁
    apply hb₂.trans' (le_of_eq _)
    unfold rateAvg
    have heq (i : Fin (n (φ k))) : (U k i-A k)^2 = (U k i)^2 - (2*A k)*U k i+(A k)^2 := by ring
    simp_rw [heq]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
    ring
  have ht := (hlimU2.sub ((hlimA.const_mul (2:ℝ)).mul hlimU)).add (hlimA.pow 2)
  have hlast := le_of_tendsto_of_tendsto ht (hlimr2.const_mul (9*(d:ℝ))) hfineq
  have hm : Measurable Ar := Finset.measurable_sum _ fun j _ =>
    hf.comp ((measurable_pi_apply j).comp hx.snd)
  have hi : Integrable Ar ν := integral_bounded hm (Eventually.of_forall fun ω => hB (x ω))
  have hi2 : Integrable (fun ω => (Ar ω)^2) ν := by
    apply integral_bounded (hm.pow_const 2) (B:=((d:ℝ)*K)^2)
    apply Eventually.of_forall
    intro ω
    change |(Ar ω)^2| ≤ ((d:ℝ)*K)^2
    rw [abs_of_nonneg (sq_nonneg (Ar ω))]
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (hB (x ω)) 2)
  have heq (ω : V → Bool) : (Ar ω-C)^2 = (Ar ω)^2-(2*C)*Ar ω+C^2 := by ring
  simp_rw [heq]
  have hsub : Integrable (fun ω => (Ar ω)^2-(2*C)*Ar ω) ν := hi2.sub (hi.const_mul (2*C))
  rw [integral_add hsub (integrable_const (C^2)),
    integral_sub hi2 (hi.const_mul (2*C)),integral_const_mul,integral_const,
    Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact hlast

set_option maxHeartbeats 650000 in
/-- The paper's residual squared and centered-field variance estimates,
with the precise finite event from the Friedman specification. -/
theorem CoverLimit.tail_residual_variance (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l q β τ : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (wide : Field.Wide d β)
    (hx : Measurable x) (hn : ∀ᶠ k in atTop, 0 < n k)
    (hs : ∀ᶠ k in atTop, ∀ y : Fin (n k) → ℝ,
      (∑ i, ((∑ j, if (F k).Adj i j then y j else 0)-(d:ℝ)*((∑ j, y j)/(n k:ℝ)))^2)
        ≤ 9*(d:ℝ)*(∑ j, (y j)^2))
    (hl : 0 < l) (hq : 0 < q) (hqt : q ≤ τ) (ht : τ ≤ power d (-β))
    (ha : ∀ᵐ ω ∂ν, Aligned l (x ω)) (hno : ∀ᵐ ω ∂ν, Nonatom τ (x ω))
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω))) :
    let r := fun ω => lowResidual q τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
    let C := (d:ℝ)*(∫ ω, r ω ∂ν)
    let E := ∫ ω, (r ω)^2/lowWeight q τ (x ω).1 ∂ν
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    E ≤ 100*L d*P →
    (∫ ω, (Ar ω-C)^2 ∂ν) ≤ 9*(d:ℝ)*(∫ ω, (r ω)^2 ∂ν) ∧
      (∫ ω, (Ar ω-C)^2 ∂ν) ≤ 1800*(d:ℝ)*power d (-β)*L d*P := by
  intro r Ar C E P hE
  let D := power d (-β)
  let f := fun p => lowResidual q τ (max 0 p)
  let w := fun ω => lowWeight q τ (x ω).1
  let e := fun ω => (r ω)^2/w ω
  have hD : 0 ≤ D := rpow_nonneg wide.hp.le _
  have hsmall : D ≤ 0.01 := by
    have hh : D ≤ Vacancy.tiny d β :=
      rpow_le_rpow_of_exponent_le wide.toReady.one (by linarith [wide.pos])
    linarith only [hh,wide.negligible]
  have hres : Measurable (lowResidual q τ) := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id)
    (((measurable_log.comp (measurable_const.sub (measurable_id.div_const _))).neg).sub_const _)
  have hmF : Measurable f := hres.comp (continuous_const.max continuous_id).measurable
  have hb (p : ℝ) : |f p| ≤ 4*D := by
    have hc := lowWeight_control hq hqt ht hsmall (z:=max 0 p) (le_max_left _ _)
    exact hc.2.trans (by linarith only [hc.1.2])
  have hcv : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      0 ≤ coord (x ω) i ∧ coord (x ω) i ≠ τ ∧
      Tendsto (fun k => coord (msgStar N v ω l (R k)) i) atTop (𝓝 (coord (x ω) i)) := by
    filter_upwards [ha,hno,hlim] with ω hae hne hw
    have he := hae.equation hl
    intro i
    cases i with
    | none => exact ⟨he.1.le,hne.1,hw.fst_nhds⟩
    | some j => exact ⟨(he.2.2.1 j).1.le,hne.2 j,(tendsto_pi_nhds.mp hw.snd_nhds) j⟩
  have hlim' : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun k => f (coord (msgStar N v ω l (R k)) i)) atTop (𝓝 (f (coord (x ω) i))) := by
    filter_upwards [hcv] with ω hω i
    obtain ⟨h₀,h₁,h₂⟩ := hω i
    simpa only [f,max_eq_right h₀] using
      (lowWeight_tendsto hq hqt (ht.trans hsmall) h₀ h₁ h₂).1
  have hh := h.tail_centered_variance rev hx hn hs f hmF (show 0 ≤ 4*D by positivity) hb hlim'
  have hr : (fun ω => f (x ω).1) =ᵐ[ν] r := by
    filter_upwards [hcv] with ω hω
    have hp : 0 ≤ (x ω).1 := (hω none).1
    simp [f,r,max_eq_right hp]
  have hA : (fun ω => ∑ j, f ((x ω).2 j)) =ᵐ[ν] Ar := by
    filter_upwards [hcv] with ω hω
    have hp (j : Fin d) : 0 ≤ (x ω).2 j := (hω (some j)).1
    simp [f,Ar,max_eq_right (hp _)]
  have heq : (d:ℝ)*(∫ ω, f (x ω).1 ∂ν) = C := by unfold C; rw [integral_congr_ae hr]
  dsimp only at hh
  rw [heq] at hh
  have hcLeft : (∫ ω, ((∑ j, f ((x ω).2 j))-C)^2 ∂ν) = ∫ ω, (Ar ω-C)^2 ∂ν :=
    integral_congr_ae (hA.mono fun _ h => by simp only [h])
  have hcRight : (∫ ω, (f (x ω).1)^2 ∂ν) = ∫ ω, (r ω)^2 ∂ν :=
    integral_congr_ae (hr.mono fun _ h => by simp only [h])
  rw [hcLeft,hcRight] at hh
  refine ⟨hh,hh.trans ?_⟩
  have hlocal : ∀ᵐ ω ∂ν, 0 ≤ w ω ∧ w ω ≤ 2*D ∧ |r ω| ≤ 2*w ω := by
    filter_upwards [hcv] with ω hω
    have hp : 0 ≤ (x ω).1 := (hω none).1
    have hc := lowWeight_control hq hqt ht hsmall hp
    exact ⟨hc.1.1,hc.1.2,hc.2⟩
  have hB : ∀ᵐ ω ∂ν, 0 ≤ e ω ∧ e ω ≤ 8*D ∧ (r ω)^2 ≤ (2*D)*e ω := by
    filter_upwards [hlocal] with ω hw
    rcases hw.1.eq_or_lt with hzero|hpos
    · have hr' : r ω = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa [← hzero] using hw.2.2) (abs_nonneg _))
      simp [e,hr',hD]
    · have hE₀ : 0 ≤ e ω := div_nonneg (sq_nonneg _) hpos.le
      have hh : e ω ≤ 2*|r ω| := by
        change (r ω)^2/w ω ≤ _
        apply (div_le_iff₀ hpos).mpr
        have hm := mul_le_mul_of_nonneg_left hw.2.2 (abs_nonneg (r ω))
        rw [← sq,sq_abs] at hm
        exact hm.trans_eq (by ring)
      have hsq : (r ω)^2 = e ω*w ω := by unfold e; rw [div_mul_cancel₀ _ hpos.ne']
      exact ⟨hE₀,hh.trans (by linarith only [hw.2.1,hw.2.2]),
        hsq.le.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hw.2.1 hE₀)⟩
  have hrI := integral_bounded ((hres.comp hx.fst).pow_const 2) (B:=(4*D)^2) (by
    filter_upwards [hr] with ω hw
    change |(r ω)^2| ≤ (4*D)^2
    rw [abs_of_nonneg (sq_nonneg (r ω))]
    have he : (f (x ω).1)^2 = (r ω)^2 := congrArg (· ^ (2:ℕ)) hw
    simpa only [sq_abs,he] using
      (pow_le_pow_left₀ (abs_nonneg _) (hb (x ω).1) 2))
  have hwm : Measurable w := (measurable_const.ite
    (measurableSet_lt measurable_const hx.fst) (hx.fst.add_const q))
  have heI : Integrable e ν := integral_bounded
    (((hres.comp hx.fst).pow_const 2).div hwm) (B:=8*D)
      (hB.mono fun ω h => by
        rw [abs_of_nonneg h.1]
        exact h.2.1)
  have hbound := integral_mono_ae hrI (heI.const_mul (2*D)) (hB.mono fun _ h => h.2.2)
  rw [integral_const_mul] at hbound
  have h₂ := hbound.trans (mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*D by positivity))
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 9*(d:ℝ))).trans_eq (by unfold D; ring)

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_centered_variance
#print axioms Transition.Band.CoverLimit.tail_residual_variance
