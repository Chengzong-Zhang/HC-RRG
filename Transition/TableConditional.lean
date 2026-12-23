import Transition.TableReveal
import Transition.SmallActivityBridgeProjection
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

open scoped InnerProductSpace
variable [Countable V] [IsProbabilityMeasure ν] {f : Record V → ℝ}


def conditional (hf : MemLp f 2 ν) (D : Set V) : Vector ν :=
  (proj_mem hf D).toLp _

omit [Countable V] [IsProbabilityMeasure ν] in
theorem conditional_coe (hf : MemLp f 2 ν) (D : Set V) :
    (conditional hf D : Record V → ℝ) =ᵐ[ν] proj ν D f :=
  (proj_mem hf D).coeFn_toLp

omit [Countable V] in
theorem conditional_inner (hf : MemLp f 2 ν) {g : Record V → ℝ} (hg : MemLp g 2 ν)
    (hm : Measurable g) (h : FixedOn ν D g) :
    ⟪conditional hf D,hg.toLp _⟫_ℝ = ⟪hf.toLp _,hg.toLp _⟫_ℝ := by
  rw [realized_inner (conditional_coe _ _) hg.coeFn_toLp,
    realized_inner hf.coeFn_toLp hg.coeFn_toLp,proj_inner hf hg hm h]

omit [Countable V] in
theorem conditional_le (hf : MemLp f 2 ν) {g : Record V → ℝ} (hg : MemLp g 2 ν)
    (hm : Measurable g) (h : FixedOn ν D g) :
    ‖hf.toLp _ - conditional hf D‖^2 ≤ ∫ x, (f x - g x)^2 ∂ν := by
  have he : ‖hf.toLp _ - hg.toLp _‖^2 = ∫ x, (f x - g x)^2 ∂ν := by
    rw [square_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp _) (hg.toLp _),hf.coeFn_toLp,hg.coeFn_toLp]
      with x hx hx' hx''
    rw [hx,Pi.sub_apply,hx',hx'']
  have h₁ := conditional_inner hf hg hm h
  have h₂ := conditional_inner hf (proj_mem hf D) proj_measurable (proj_fixed _ _ _)
  change ⟪conditional hf D,conditional hf D⟫_ℝ = ⟪hf.toLp _,conditional hf D⟫_ℝ at h₂
  rw [← he,norm_sub_sq_real,norm_sub_sq_real,← h₁,← h₂,real_inner_self_eq_norm_sq]
  linarith only [norm_sub_sq_real (conditional hf D) (hg.toLp _),
    sq_nonneg ‖conditional hf D - hg.toLp _‖]

theorem Reversible.conditional_fixed (hr : Reversible N ν l) (hf : MemLp f 2 ν)
    {i : V} (hi : i ∈ D) : hr.operator i (conditional hf D) = conditional hf D := by
  apply (hr.fixed_iff _ _).mpr
  filter_upwards [conditional_coe hf D,(hr.db i).toggles hr.positive hr.consistent
    (conditional_coe hf D),(proj_fixed ν D f) i hi] with x hx hx' hx''
  exact (hx'.trans hx'').trans hx.symm

theorem conditional_limit (hr : Reversible N ν l) (hf : MemLp f 2 ν)
    (J : ℕ → Set V) (hJ : Monotone J) :
    ∃ z : Vector ν, Tendsto (fun n => conditional hf (J n)) atTop (𝓝 z) ∧
      FixedOn ν (⋃ n, J n) z := by
  have h (i j : ℕ) (hij : i ≤ j) :
      ⟪conditional hf (J i),conditional hf (J j)⟫_ℝ =
        ⟪conditional hf (J j),conditional hf (J j)⟫_ℝ :=
    (conditional_inner hf (proj_mem hf (J j)) proj_measurable
      (fun k hk => proj_fixed _ (J j) _ k (hJ hij hk))).trans
      (conditional_inner hf (proj_mem hf (J j)) proj_measurable (proj_fixed _ _ _)).symm
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (Band.shell_cauchy _ h)
  refine ⟨z,hz,?_⟩
  intro i hi
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hi
  apply (hr.fixed_iff i z).mp
  exact tendsto_nhds_unique_of_eventuallyEq (((hr.operator i).continuous.tendsto z).comp hz)
    hz ((eventually_ge_atTop k).mono fun n hn => hr.conditional_fixed hf (hJ hn hk))

end
end Transition.Table

#print axioms Transition.Table.conditional_limit
#print axioms Transition.Table.conditional_le
