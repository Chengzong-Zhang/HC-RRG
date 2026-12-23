import Transition.RateShellL2
import Mathlib.Probability.Martingale.Convergence

namespace Transition.BranchFiltration
open Classical Filter MeasureTheory Finset
open scoped Topology InnerProductSpace
noncomputable section

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}

def project (F : Filtration ℕ m) (f : Ω →₂[μ] ℝ) (k : ℕ) : Ω →₂[μ] ℝ :=
  condExpL2 ℝ ℝ (F.le k) f

theorem residual_orthogonal (F : Filtration ℕ m) (f : Ω →₂[μ] ℝ)
    {i j : ℕ} (h : i ≤ j) :
    ⟪f-project F f j,project F f i⟫_ℝ = 0 := by
  have hp : project F f i ∈ lpMeas ℝ ℝ (F j) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ((aestronglyMeasurable_condExpL2 (F.le i) f).mono (F.mono h))
  letI : Fact (F j ≤ m) := ⟨F.le j⟩
  exact (lpMeas ℝ ℝ (F j) 2 μ).orthogonalProjection_inner_eq_zero f _ hp

theorem project_tendsto_top [IsFiniteMeasure μ] (F : Filtration ℕ m)
    (hF : (⨆ k, F k) = m) (f : Ω →₂[μ] ℝ) :
    Tendsto (project F f) atTop (𝓝 f) := by
  let r (k : ℕ) := f-project F f k
  have hp (i j : ℕ) (h : i ≤ j) : ⟪r i,r j⟫_ℝ = ⟪r j,r j⟫_ℝ := by
    rw [real_inner_comm (r j) (r i)]
    have he : r i = r j + (project F f j-project F f i) := by unfold r; abel
    have h₀ : ⟪r j,project F f j⟫_ℝ = 0 := residual_orthogonal F f le_rfl
    have h₁ : ⟪r j,project F f i⟫_ℝ = 0 := residual_orthogonal F f h
    rw [he,inner_add_right,inner_sub_right _ (project F f j),h₀,h₁,sub_self,add_zero]
  obtain ⟨r₀,hr⟩ := cauchySeq_tendsto_of_complete (Band.shell_cauchy r hp)
  have ht : Tendsto (project F f) atTop (𝓝 (f-r₀)) := by
    refine (tendsto_const_nhds.sub hr).congr (fun k => ?_)
    unfold r
    abel
  have hp_ae (k : ℕ) : ((project F f k : Ω →₂[μ] ℝ):Ω→ℝ) =ᵐ[μ] μ[(f:Ω→ℝ)|F k] := by
    have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le k)
    simpa only [project,Lp.toLp_coeFn] using h
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun k => project F f k x) atTop (𝓝 (f x)) := by
    have h := tendsto_ae_condExp (μ := μ) (ℱ := F) (f:Ω→ℝ)
    rw [hF,condExp_of_stronglyMeasurable le_rfl (Lp.stronglyMeasurable f)
      ((Lp.memLp f).integrable (by norm_num))] at h
    have h' := ae_all_iff.mpr hp_ae
    filter_upwards [h,h'] with x ht' hp'
    exact ht'.congr fun k => (hp' k).symm
  have htm := tendstoInMeasure_of_tendsto_ae
    (fun k => (Lp.stronglyMeasurable (project F f k)).aestronglyMeasurable) hpt
  have he : f-r₀ = f := Lp.ext (tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp ht) htm)
  rwa [he] at ht

theorem sum_increment_squares (F : Filtration ℕ m) (f : Ω →₂[μ] ℝ) (k : ℕ) :
    (∑ j ∈ range k, ‖project F f (j+1)-project F f j‖^2) =
      ‖f-project F f 0‖^2-‖f-project F f k‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    have ho : ⟪f-project F f (k+1),project F f (k+1)-project F f k⟫_ℝ = 0 := by
      rw [inner_sub_right,residual_orthogonal F f le_rfl,
        residual_orthogonal F f (Nat.le_succ k),sub_self]
    have he : f-project F f k =
        (f-project F f (k+1))+(project F f (k+1)-project F f k) := by abel
    have he' := norm_add_sq_real (f-project F f (k+1)) (project F f (k+1)-project F f k)
    rw [← he,ho] at he'
    linarith only [he']

/-- In a filtration that reveals the entire configuration, squared
conditional-expectation increments exhaust the L² variation. -/
theorem hasSum_increment_squares [IsFiniteMeasure μ] (F : Filtration ℕ m)
    (hF : (⨆ k, F k) = m) (f : Ω →₂[μ] ℝ) :
    HasSum (fun j => ‖project F f (j+1)-project F f j‖^2) (‖f-project F f 0‖^2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => sq_nonneg ‖project F f (j+1)-project F f j‖) _).mpr
  simp_rw [sum_increment_squares]
  have hR : Tendsto (fun k => f-project F f k) atTop (𝓝 (f-f)) :=
    tendsto_const_nhds.sub (project_tendsto_top F hF f)
  have h := hR.norm.pow 2
  simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] using
    (tendsto_const_nhds.sub h :
      Tendsto (fun k => ‖f-project F f 0‖^2-‖f-project F f k‖^2) atTop
        (𝓝 (‖f-project F f 0‖^2-‖f-f‖^2)))

/-- An absolutely summable nonnegative variance allocation can absorb a
strictly smaller contribution from the next generation. -/
theorem absorb_levels (W D : ℕ → ℝ) (hw : Summable W) (hd : Summable D)
    (hW : ∀ k, 0 ≤ W k) (hstep : ∀ k, W k ≤ 2*D k+(1/2:ℝ)*W (k+1)) :
    (∑' k, W k) ≤ 4*∑' k, D k := by
  have hs : Summable (fun k => W (k+1)) := (summable_nat_add_iff 1).mpr hw
  have ht := hw.tsum_le_tsum hstep ((hd.mul_left 2).add (hs.mul_left (1/2)))
  rw [Summable.tsum_add (hd.mul_left 2) (hs.mul_left (1/2)),tsum_mul_left,tsum_mul_left] at ht
  have hh := hw.sum_add_tsum_nat_add 1
  rw [sum_range_one] at hh
  linarith only [ht,hh,hW 0]

end
end Transition.BranchFiltration

#print axioms Transition.BranchFiltration.hasSum_increment_squares
#print axioms Transition.BranchFiltration.absorb_levels
