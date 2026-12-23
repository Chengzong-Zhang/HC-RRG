import Transition.SmallActivityBridgeSeries
import Transition.SmallActivityBridgePartial
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open MeasureTheory
variable {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V} {o : V}
  {ν : Measure (Record V)} {l : ℝ}

def remoteCost (T : SimpleGraph V) (N : V → Fin d → V) (o : V) (l : ℝ)
    (j : V) (x : Record V) :=
  if o ≠ j ∧ ¬ T.Adj o j then l^2 * freeIndicator N o x * changeCost N o j x else 0

theorem change_nn (N : V → Fin d → V) (o j : V) (x : Record V) :
    0 ≤ changeCost N o j x := by
  unfold changeCost freeIndicator
  split <;> positivity

theorem remote_nn (T : SimpleGraph V) (N : V → Fin d → V) (o : V) (l : ℝ) (j : V)
    (x : Record V) : 0 ≤ remoteCost T N o l j x := by
  unfold remoteCost freeIndicator
  split_ifs <;> try simp only [mul_zero,zero_mul,mul_one]
  all_goals
    first | exact le_rfl | exact mul_nonneg (sq_nonneg _) (change_nn _ _ _ _)

theorem remote_le (T : SimpleGraph V) (N : V → Fin d → V) (o : V) (l : ℝ) (j : V)
    (x : Record V) : remoteCost T N o l j x ≤ l^2 * changeCost N o j x := by
  unfold remoteCost freeIndicator
  split_ifs <;> try simp only [mul_zero,zero_mul,mul_one]
  all_goals
    first | exact le_rfl | exact mul_nonneg (sq_nonneg _) (change_nn _ _ _ _)

variable [Countable V] [IsProbabilityMeasure ν]

theorem integrable_change (hb : ∀ᵐ x ∂ν, Bounded B x) (N : V → Fin d → V) (o j : V) :
    Integrable (changeCost N o j) ν := by
  have hc : Continuous (changeCost N o j) :=
    (free_continuous N j).mul (by fun_prop)
  apply (integrable_const (μ:=ν) ((2*B)^2)).mono' hc.measurable.aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (change_nn _ _ _ _)]
  simpa [changeSum] using change_bound N o {j} hx

theorem integrable_remote (hb : ∀ᵐ x ∂ν, Bounded B x) (T : SimpleGraph V)
    (N : V → Fin d → V) (o : V) (l : ℝ) (j : V) :
    Integrable (remoteCost T N o l j) ν := by
  have hc : Continuous (remoteCost T N o l j) := by
    unfold remoteCost
    by_cases he : o ≠ j ∧ ¬ T.Adj o j
    · simp only [if_pos he]
      exact (continuous_const.mul (free_continuous N o)).mul
        ((free_continuous N j).mul (by fun_prop))
    simp only [if_neg he]
    exact continuous_const
  apply ((integrable_change hb N o j).const_mul (l^2)).mono' hc.measurable.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (remote_nn _ _ _ _ _ _)]
  exact remote_le _ _ _ _ _ _

theorem br_H (hb : ∀ᵐ x ∂ν, Bounded B x) {D : ℝ}
    (h : ∀ S : Finset V, (∀ j ∈ S, o ≠ j ∧ ¬ T.Adj o j) →
      l^2 * (∫ x, changeSum N o S x ∂ν) ≤ D) :
    (∀ᵐ x ∂ν, Summable fun j => remoteCost T N o l j x) ∧
    Summable (fun j => ∫ x, remoteCost T N o l j x ∂ν) ∧
    (∫ x, ∑' j, remoteCost T N o l j x ∂ν) ≤ D := by
  refine energy_series _ (integrable_remote hb T N o l) (remote_nn T N o l) ?_
  intro S
  let S' := S.filter fun j => o ≠ j ∧ ¬ T.Adj o j
  refine le_trans ?_ (h S' (fun _ hj => (mem_filter.mp hj).2))
  rw [← integral_const_mul]
  refine integral_mono (integrable_finset_sum _ (fun j _ => integrable_remote hb T N o l j))
    ((integrable_finset_sum _ (fun j _ => integrable_change hb N o j)).const_mul _) ?_
  intro x
  change _ ≤ l^2 * ∑ j ∈ S', changeCost N o j x
  rw [mul_sum]
  unfold S'
  rw [sum_filter]
  refine sum_le_sum fun j _ => ?_
  split
  · exact remote_le _ _ _ _ _ _
  next h => simp [remoteCost,h]
end
end Transition.Table
#print axioms Transition.Table.br_H