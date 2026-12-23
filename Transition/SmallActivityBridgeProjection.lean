import Transition.SmallActivityBridgeProjected
import Transition.TableInvariantLabels
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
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
variable {D U : Set V} {f g : Record V → ℝ}

def FixedOn (ν : Measure (Record V)) (D : Set V) (f : Record V → ℝ) :=
  ∀ i ∈ D, ∀ᵐ t ∂ν, f (shift i t) = f t

def proj (ν : Measure (Record V)) (D : Set V) (f : Record V → ℝ) :=
  ν[f | (invariantLabels ν D).sets]

theorem proj_measurable : Measurable (proj ν D f) :=
  (stronglyMeasurable_condExp.mono invariant_sub).measurable

theorem fixed_of_measurable (hf : Measurable[(invariantLabels ν D).sets] f) :
    FixedOn ν D f := by
  intro i hi
  have hq (r : ℚ) : ∀ᵐ t ∂ν, f (shift i t) < (r:ℝ) ↔ f t < (r:ℝ) :=
    (show Stable ν D (f ⁻¹' Set.Iio (r:ℝ)) from hf measurableSet_Iio).2 i hi
  filter_upwards [ae_all_iff.mpr hq] with t ht
  rcases lt_trichotomy (f (shift i t)) (f t) with h|h|h
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact (not_le_of_gt ((ht r).mp hr) hr'.le).elim
  · exact h
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
  exact (not_le_of_gt ((ht r).mpr hr) hr'.le).elim

theorem proj_fixed (ν : Measure (Record V)) (D : Set V) (f : Record V → ℝ) :
    FixedOn ν D (proj ν D f) :=
  fixed_of_measurable stronglyMeasurable_condExp.measurable

theorem proj_mem (hf : MemLp f 2 ν) (D : Set V) : MemLp (proj ν D f) 2 ν :=
  hf.condExp

variable [IsFiniteMeasure ν]

theorem proj_inner (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hmg : Measurable g)
    (h : FixedOn ν D g) :
    (∫ t, proj ν D f t * g t ∂ν) = ∫ t, f t * g t ∂ν := by
  have hs := condExp_mul_of_stronglyMeasurable_left
    (invariant_measurable hmg h).stronglyMeasurable (hg.integrable_mul hf) (hf.integrable one_le_two)
  rw [show (fun t => proj ν D f t * g t) = g * proj ν D f by funext t;exact mul_comm _ _,
    show (fun t => f t * g t) = g * f by funext t;exact mul_comm _ _]
  exact (integral_congr_ae hs.symm).trans (integral_condExp invariant_sub)

theorem proj_setIntegral (hf : Integrable f ν) {A : Set (Record V)} (ha : Stable ν D A) :
    (∫ t in A, proj ν D f t ∂ν) = ∫ t in A, f t ∂ν :=
  setIntegral_condExp invariant_sub hf ha

theorem proj_le (hf : MemLp f 2 ν) (D : Set V) :
    (∫ t, (proj ν D f t)^2 ∂ν) ≤ ∫ t, (f t)^2 ∂ν := by
  have hp := proj_mem hf D
  have hi := proj_inner hf hp proj_measurable (proj_fixed _ D _)
  simp only [sq]
  have hh := integral_mono
    ((((hf.integrable_mul hp).const_mul 2).sub (hp.integrable_mul hp)))
    (hf.integrable_mul hf)
    (show ∀ t, 2*(f t * proj ν D f t) - proj ν D f t * proj ν D f t ≤ f t * f t
      from fun t => by nlinarith only [sq_nonneg (f t-proj ν D f t)])
  rw [integral_sub' ((hf.integrable_mul hp).const_mul 2) (hp.integrable_mul hp),
    integral_const_mul] at hh
  simp only [Pi.mul_apply] at hh
  linarith only [hh,hi]
end
end Transition.Table
#print axioms Transition.Table.proj_le