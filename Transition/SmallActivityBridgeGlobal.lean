import Transition.SmallActivityBridgeDoubleFree
import Transition.TableConditional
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

theorem Projects.agrees (hr : Reversible N ν l) {x m : Vector ν} (h : Projects x m)
    (hf : MemLp f 2 ν) (hx : x =ᵐ[ν] f) : m =ᵐ[ν] proj ν Set.univ f := by
  let c := conditional hf Set.univ
  have hc : Invariant c := fun i => (hr.fixed_iff i c).mp (hr.conditional_fixed hf (Set.mem_univ _))
  have he (z : Vector ν) (hz : Invariant z) : ⟪c,z⟫_ℝ = ⟪m,z⟫_ℝ := by
    rw [h.2 z hz,realized_inner (x:=c) (z:=z) (conditional_coe _ _) EventuallyEq.rfl,
      realized_inner (x:=x) (z:=z) hx EventuallyEq.rfl]
    exact proj_inner hf (Lp.memLp z) (Lp.stronglyMeasurable z).measurable (fun i _ => hz i)
  have hmc : m = c := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,he m h.1,he c hc]
    ring
  rw [hmc]
  exact conditional_coe hf _

theorem LimitData.global_lower {C : ℝ} {y : ℕ → ℝ} (h : LimitData T N v ν C B y)
    (ht : T.Connected) (hN : TreePorts T N) (hl : 0 < y 0) :
    -(C * ∫ t, (proj ν Set.univ (mark v) t)^2 ∂ν) ≤
      ∑ i, ∫ t, proj ν Set.univ (mark v) t * proj ν Set.univ (mark (N v i)) t ∂ν := by
  have hr : Reversible N ν (y 0) := ⟨hl,h.consistent,h.db⟩
  obtain ⟨x,m,hx,_,hm,he⟩ := h.projected ht hN hl
  have h' (z : V) := (hm z).agrees hr (mark_mem h.bounded z) (hx z)
  simp_rw [realized_inner (h' v) (h' _)] at he
  simpa only [sq] using he

theorem Mixing.global_square (h : Mixing T N a ν l p q) (hf : MemLp (mark v) 2 ν) :
    (∫ t, (proj ν Set.univ (mark v) t)^2 ∂ν) ≤ density d l q * ∫ t, (mark v t)^2 ∂ν := by
  let X := proj ν Set.univ (mark v)
  let c := density d l q
  have hi := proj_fixed ν Set.univ (mark v)
  have hx := proj_mem hf Set.univ
  have he : (∫ t in freeSet N v, (X t)^2 ∂ν) = c * ∫ t, (X t)^2 ∂ν := by
    have hm := integral_scaling (show Measurable (fun t => X t ^ 2) from proj_measurable.pow_const 2)
      (show FixedOn ν Set.univ (fun t => X t ^ 2) from fun i h' =>
        (hi i h').mono fun _ ht => congrArg (·^2) ht)
      (free_measurable N v) MeasurableSet.univ h.density_pos.le
      (fun S hS => by rw [Set.inter_univ];exact h.invariant_free hS)
    rwa [setIntegral_univ] at hm
  have he' : (∫ t in freeSet N v, mark v t * X t ∂ν) = ∫ t, (X t)^2 ∂ν := by
    rw [show (fun t => (X t)^2) = (fun t => X t * X t) by funext t;rw [sq],
      proj_inner hf hx proj_measurable hi,← integral_indicator (free_measurable N v)]
    apply integral_congr_ae
    filter_upwards [mark_support h.rev v] with t ht
    by_cases h' : t ∈ freeSet N v
    · exact Set.indicator_of_mem h' _
    rw [Set.indicator_of_not_mem h',ht h',zero_mul]
  have h₁ : Integrable (fun t => mark v t * X t) (ν.restrict (freeSet N v)) :=
    (hf.integrable_mul hx).restrict
  have h₂ : Integrable (fun t => X t ^ 2) (ν.restrict (freeSet N v)) := hx.integrable_sq.restrict
  have hh := integral_mono ((h₁.const_mul (2*c)).sub h₂) (hf.integrable_sq.restrict.const_mul (c^2))
    (show ∀ t, 2*c*(mark v t * X t) - X t^2 ≤ c^2 * (mark v t)^2 from fun t =>
      by nlinarith only [sq_nonneg (c * mark v t - X t)])
  rw [integral_sub' (h₁.const_mul (2*c)) h₂,integral_const_mul,he',he,integral_const_mul] at hh
  have hm := setIntegral_le_integral (s:=freeSet N v) hf.integrable_sq
    (Eventually.of_forall fun t => sq_nonneg (mark v t))
  apply le_of_mul_le_mul_left _ (show 0 < c from h.density_pos)
  change c * (∫ t, X t ^ 2 ∂ν) ≤ c * (c * _)
  linarith only [hh,mul_le_mul_of_nonneg_left hm (sq_nonneg c)]

end
end Transition.Table
#print axioms Transition.Table.LimitData.global_lower
#print axioms Transition.Table.Mixing.global_square
