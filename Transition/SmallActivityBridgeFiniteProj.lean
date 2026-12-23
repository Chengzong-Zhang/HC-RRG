import Transition.SmallActivityBridgeCore
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν : Measure (Record V)} {C : ℝ} {y : ℕ → ℝ} {l : ℝ}
namespace Reversible
variable [Countable V] (h : Reversible N ν l)

def finiteProj (k : ℕ) (i : V) (x : Vector ν) : Vector ν :=
  (LinearMap.eqLocus (h.round k i) 1).orthogonalProjection x

theorem finiteProj_fixed (k : ℕ) (i : V) (x : Vector ν) :
    h.round k i (h.finiteProj k i x) = h.finiteProj k i x :=
  ((LinearMap.eqLocus (h.round k i) 1).orthogonalProjection x).property

theorem finiteProj_inner (k : ℕ) (i : V) (x y : Vector ν) (hy : h.round k i y = y) :
    ⟪h.finiteProj k i x,y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have hs := (LinearMap.eqLocus (h.round k i) 1).orthogonalProjection_inner_eq_zero x y
    (show y ∈ LinearMap.eqLocus (h.round k i) 1 from hy)
  rw [inner_sub_left,sub_eq_zero] at hs
  exact hs.symm

theorem finiteProj_approx (k : ℕ) {x : V → Vector ν} (hx : x ∈ core N ν) :
    (fun i => h.finiteProj k i (x i)) ∈ Approx N ν := by
  let f (r : ℕ) (i : V) := (⇑(h.round k i))^[r] (x i)
  have hf (r : ℕ) : f r ∈ core N ν := by
    induction r with
    | zero => exact hx
    | succ r ih =>
      simpa only [f,Function.iterate_succ_apply'] using h.round_core k ih
  let y (m : ℕ) := (m:ℝ)⁻¹ • ∑ r ∈ range m, f r
  have hy (m) : y m ∈ Approx N ν :=
    by
      have h' : y m ∈ core N ν :=
        (core N ν).smul_mem _ ((core N ν).sum_mem (fun j _ => hf j))
      unfold Approx
      apply subset_closure
      exact h'
  have ht : Tendsto y atTop (𝓝 (fun i => h.finiteProj k i (x i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hn : ‖h.round k i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => by rw [one_mul];exact h.round_le _ _ _)
    simpa only [y,Pi.smul_apply,Finset.sum_apply,f,birkhoffAverage,birkhoffSum,id_eq,finiteProj]
      using (h.round k i).tendsto_birkhoffAverage_orthogonalProjection hn (x i)
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hy)

theorem finiteProj_converges (i : V) (x : Vector ν) :
    ∃ y : Vector ν, Tendsto (fun k => h.finiteProj k i x) atTop (𝓝 y) ∧
      (∀ k, h.round k i y = y) ∧
      ∀ z, (∀ k, h.round k i z = z) → ⟪y,z⟫_ℝ = ⟪x,z⟫_ℝ := by
  have hp (r s : ℕ) (hrs : r ≤ s) :
      ⟪h.finiteProj r i x,h.finiteProj s i x⟫_ℝ =
      ⟪h.finiteProj s i x,h.finiteProj s i x⟫_ℝ :=
    (h.finiteProj_inner r i x _ (h.decreasing i _ hrs (h.finiteProj_fixed s i x))).trans
      (h.finiteProj_inner s i x _ (h.finiteProj_fixed s i x)).symm
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (shell_cauchy
    (fun k => h.finiteProj k i x) hp)
  refine ⟨y,hy,fun r => ?_,fun z hz => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (((h.round r i).continuous.tendsto y).comp hy) hy
      ((eventually_ge_atTop r).mono fun s hs => h.decreasing i _ hs (h.finiteProj_fixed s i x))
  exact tendsto_nhds_unique_of_eventuallyEq (hy.inner (tendsto_const_nhds (x:=z)))
    tendsto_const_nhds (Eventually.of_forall fun r => h.finiteProj_inner r i x z (hz r))
end Reversible
end
end Transition.Table
#print axioms Transition.Table.Reversible.finiteProj_approx
#print axioms Transition.Table.Reversible.finiteProj_converges