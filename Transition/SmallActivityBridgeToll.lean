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

def toll (T : SimpleGraph V) (N : V → Fin d → V) (ν : Measure (Record V)) (l : ℝ)
    (v z : V) := ∫ x, remoteCost T N v l z x ∂ν

theorem toll_nn (T : SimpleGraph V) (N : V → Fin d → V) (ν : Measure (Record V))
    (l : ℝ) (v z : V) : 0 ≤ toll T N ν l v z := integral_nonneg (remote_nn _ _ _ _ _)

def jump (f : Record V → ℝ) (u : V) (t : Record V) :=
  ENNReal.ofReal ((f t - f (shift u t))^2)

theorem jump_measurable (hf : Measurable f) (u : V) : Measurable (jump f u) :=
  ((hf.sub (hf.comp (shift_continuous _).measurable)).pow_const 2).ennreal_ofReal

theorem remote_jump (hb : ∀ᵐ x ∂ν, Bounded B x) {z : V} (hz : v ≠ z ∧ ¬ T.Adj v z) :
    ENNReal.ofReal (toll T N ν l v z) =
      (ENNReal.ofReal (l^2)) * ∫⁻ t in freeSet N v ∩ freeSet N z, jump (mark v) z t ∂ν := by
  rw [toll,ofReal_integral_eq_lintegral_ofReal (integrable_remote hb T N v l z)
    (Eventually.of_forall (remote_nn _ _ _ _ _)),
    ← lintegral_indicator ((free_measurable _ _).inter (free_measurable _ _)),
    ← lintegral_const_mul _ ((jump_measurable (mark_measurable _) _).indicator
      ((free_measurable _ _).inter (free_measurable _ _)))]
  apply lintegral_congr
  intro t
  have he : (mark v t - mark v (shift z t))^2 = (t.2 v [z] - t.2 v [])^2 := (sub_sq_comm _ _)
  by_cases hv : legal N v t <;> by_cases hz' : legal N z t <;>
    simp [remoteCost,hz,changeCost,freeIndicator,hv,hz',Set.indicator,freeSet,jump,he,
      ENNReal.ofReal_mul (sq_nonneg l)]

theorem jump_death (hr : Reversible N ν l) (hs : Stable ν D (freeSet N v))
    {z : V} (hz : z ∈ D) (hf : Measurable f) :
    (∫⁻ t in occupiedSet z, jump (f-proj ν D f) z t ∂ν.restrict (freeSet N v)) =
      ENNReal.ofReal l * ∫⁻ t in freeSet N v ∩ freeSet N z, jump f z t ∂ν := by
  have hh := (hr.db z).restrict hs.1 (hs.2 z hz)
  unfold MeasureDB at hh
  rw [hh,lintegral_smul_measure,smul_eq_mul,
    lintegral_map (jump_measurable (f:=f-proj ν D f) (hf.sub proj_measurable) z) (shift_continuous z).measurable,
    Measure.restrict_restrict (free_measurable N z),Set.inter_comm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hr.consistent,ae_restrict_of_ae (proj_fixed ν D f z hz)]
    with t ht he
  have h₁ : shift z (shift z t) = t := ht.involution [] z
  simp only [jump,Pi.sub_apply,h₁,he,sub_sub_sub_cancel_right,sub_sq_comm (f (shift z t))]

theorem toll_slice (h : Mixing T N a ν l p q) (hb : ∀ᵐ x ∂ν, Bounded B x)
    {z : V} (hz : z ∈ Frond a v i) :
    ENNReal.ofReal (toll T N ν l v z) =
      (ENNReal.ofReal l * ν (freeSet N v)) *
        ∫⁻ t in occupiedSet z, jump (fluct ν (Frond a v i) v) z t ∂slice ν N v := by
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  have hf := frond_far hs hz
  have hr : v ≠ z ∧ ¬ T.Adj v z := by
    refine ⟨hf.1.symm,fun hh => ?_⟩
    obtain ⟨j,hj⟩ := h.markov.ports.complete _ _ hh
    exact hf.2 j hj.symm
  rw [remote_jump hb hr,slice,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    fluct,jump_death h.rev (stable_free h.rev (fun _ h => frond_far hs h)) hz (mark_measurable v),
    ← mul_assoc, mul_assoc (ENNReal.ofReal l) (ν (freeSet N v)),
    ENNReal.mul_inv_cancel (h.free_probability v).ne' (measure_ne_top _ _),mul_one,
    ENNReal.ofReal_pow h.rev.positive.le,sq,mul_assoc]
end
end Transition.Table
#print axioms Transition.Table.toll_slice
