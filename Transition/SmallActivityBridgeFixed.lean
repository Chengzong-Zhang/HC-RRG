import Transition.SmallActivityBridgeSpin
import Transition.SmallActivityBridgeDrawLimit
import Mathlib.Probability.UniformOn
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory ProbabilityTheory
attribute [local instance high] Small.stateFintype
section
variable {m d : ℕ} {G : Graph m} {N : V → Fin d → V}
  {π : Fin m → V → Fin m} {o : V} {w : ℝ} {R : State G → ℝ}

def fixedCover (hn : 0 < m) (hπ : ∀ j, Covers N G (π j)) (ho : ∀ j, π j o = j)
    (X : State G) : RandomCover N o G (fun j => decide (j ∈ X.val)) := by
  letI : MeasurableSpace (Fin m) := ⊤
  letI : MeasurableSingletonClass (Fin m) := ⟨fun _ => trivial⟩
  let μ : Measure (Fin m) := uniformOn Set.univ
  have hμ : IsProbabilityMeasure μ :=
    uniformOn_isProbabilityMeasure Set.finite_univ ⟨⟨0,hn⟩,Set.mem_univ _⟩
  refine ⟨Fin m,⊤,μ,hμ,π,Eventually.of_forall hπ,fun _ => trivial,?_,fun _ _ => trivial⟩
  intro v
  have hv : {j | π j o = v} = ({v} : Set (Fin m)) := by ext j;simp [ho]
  rw [hv]
  change (uniformOn Set.univ ({v} : Set (Fin m))).toReal = 1/m
  rw [uniformOn_univ,Measure.count_singleton,Fintype.card_fin,ENNReal.toReal_div]
  simp

def fixedAvg (π : Fin m → V → Fin m) (f : (V → Bool) → ℝ) (X : State G) :=
  (∑ j, f ((fun i => decide (i ∈ X.val)) ∘ π j)) / m

theorem fixed_avg (hn : 0 < m) (hπ : ∀ j, Covers N G (π j)) (ho : ∀ j, π j o = j)
    (X : State G) (f : (V → Bool) → ℝ) :
    let c := fixedCover hn hπ ho X
    (∫ w, f ((fun j => decide (j ∈ X.val)) ∘ c.proj w) ∂c.law) = fixedAvg π f X := by
  intro c
  letI := c.space
  letI := c.prob
  have h : ∀ w, c.proj w = π (c.proj w o) := fun w => (congrArg π (ho w)).symm
  let F (j : Fin m) := f ((fun i => decide (i ∈ X.val)) ∘ π j)
  have he : (∫ w, F (c.proj w o) ∂c.law) = fixedAvg π f X := by
    rw [← finite_integral c.law (fun w => c.proj w o) c.measurable F]
    simp only [mean,c.uniform,fixedAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul,F]
  rw [← he]
  exact integral_congr_ae (Eventually.of_forall fun w => congrArg
    (fun a => f ((fun i => decide (i ∈ X.val)) ∘ a)) (h w))

theorem tilt_abs_le (hw : 0 < w) (hR : normSq (law G w) R = 1) {a ε : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (he : 0 ≤ ε) (F : State G → ℝ) (hF : ∀ X, 0 ≤ F X ∧ F X ≤ 1) :
    |mean (tilted G (fun _ => w) R) F - a| ≤
      ε + mean (law G w) (fun X => if ε ≤ |F X-a| then R X^2 else 0) := by
  have h : ∑ X, law G w X * (R X)^2 = 1 := hR
  calc
    _ = |∑ X, law G w X * (R X)^2 * (F X-a)| := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,h,one_mul]
      congr 2
      exact sum_congr rfl fun _ _ => congrArg (· * _) (mul_comm _ _)
    _ ≤ ∑ X, (law G w X * (R X)^2 * ε +
        law G w X * (if ε ≤ |F X-a| then R X^2 else 0)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun X _ => ?_)
      have hp : 0 ≤ law G w X := (hardCore_pos _ _ (fun _ => hw) X).le
      rw [abs_mul,abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      split
      · have hb : |F X - a| ≤ 1 := abs_le.mpr ⟨by linarith [hF X],by linarith [hF X]⟩
        exact (mul_le_of_le_one_right (by positivity) hb).trans (le_add_of_nonneg_left (by positivity))
      next h => simpa using mul_le_mul_of_nonneg_left (le_of_not_ge h) (mul_nonneg hp (sq_nonneg _))
    _ = _ := by rw [sum_add_distrib,← sum_mul,h,one_mul];rfl
end
end
end Transition.Table
#print axioms Transition.Table.tilt_abs_le