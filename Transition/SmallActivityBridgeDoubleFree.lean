import Transition.SmallActivityBridgeFluct
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

variable [Countable V] [IsProbabilityMeasure ν]

theorem integral_scaling (hf : Measurable f) (hi : FixedOn ν D f)
    {A U : Set (Record V)} (ha : MeasurableSet A) (hu : MeasurableSet U)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S, Stable ν D S → ν.real (S ∩ A) = ν.real (S ∩ U) * c) :
    (∫ t in A, f t ∂ν) = c * ∫ t in U, f t ∂ν := by
  have hm : (ν.restrict A).map f = ENNReal.ofReal c • (ν.restrict U).map f := by
    ext S hS
    have hs := h (f ⁻¹' S) (invariant_measurable hf hi hS)
    rw [Measure.map_apply hf hS,Measure.smul_apply,Measure.map_apply hf hS,
      Measure.restrict_apply' ha,Measure.restrict_apply' hu,smul_eq_mul,mul_comm]
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top
      (measure_ne_top _ _) ENNReal.ofReal_ne_top) |>.mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
    exact hs
  have ht := congrArg (fun ρ : Measure ℝ => ∫ t, t ∂ρ) hm
  dsimp only at ht
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul,
    integral_map (f:=fun t : ℝ => t) hf.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (f:=fun t : ℝ => t) hf.aemeasurable measurable_id.aestronglyMeasurable] at ht
  exact ht

namespace Mixing
variable (h : Mixing T N a ν l p q)
include h
theorem double_free (v : V) (i : Fin d) (A : Set (Record V)) (ha : Stable ν (Frond a v i) A) :
    ν.real (A ∩ (freeSet N v ∩ freeSet N (N v i))) =
      ν.real (A ∩ freeSet N v) * (1-q)^(d-1) := by
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  have hb := ha.inter (stable_free h.rev (fun _ h => frond_far hs h))
  have hv : A ∩ freeSet N v ⊆ bit (N v i) false := fun _ ht => ht.2.2 i
  have hu := h.packet_mass (N v i) (a.next v i) (a.inj _ _)
    (fun j => hb.mono (sub_frond hs v i j)) hv (fun _ => false)
  rw [← Set.inter_assoc,neighbor_free a v i (fun _ ht => ht.2.1),
    Set.inter_eq_self_of_subset_left hv]
  simpa only [funext_iff,bit,BranchCube.mass,Bool.false_eq_true,if_false,prod_const,
    card_univ,Fintype.card_fin] using hu

theorem branch_square (hf : MemLp (mark v) 2 ν) (i : Fin d) :
    (∫ t in freeSet N v ∩ freeSet N (N v i), (proj ν (Frond a v i) (mark v) t)^2 ∂ν) ≤
      (1-q)^(d-1) * ∫ t, (mark v t)^2 ∂ν := by
  have hq := pow_nonneg (sub_nonneg.mpr h.markov.lt.le) (d-1)
  rw [integral_scaling (proj_measurable.pow_const 2)
    (fun j hj => (proj_fixed ν (Frond a v i) (mark v) j hj).mono fun _ he => congrArg (·^2) he)
    ((free_measurable N v).inter (free_measurable _ _)) (free_measurable N v)
    hq (h.double_free v i)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (proj_le hf (Frond a v i))) hq
  exact setIntegral_le_integral ((proj_mem hf _).integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _)
end Mixing
end
end Transition.Table
#print axioms Transition.Table.Mixing.branch_square
