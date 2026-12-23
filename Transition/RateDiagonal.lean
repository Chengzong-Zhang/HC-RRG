import Transition.RateBandLocal
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {A : ℕ → Type} [∀ k, Fintype (A k)]

theorem diagonal_frequency {P : ∀ k : ℕ, ∀ r, A r → ℝ} {q : ∀ r, A r → ℝ}
    (h : ∀ r, Tendsto (fun k => P k r) atTop (𝓝 (q r))) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    ∀ (f : ∀ r, A r → ℝ) (C : ℝ), 0 ≤ C → (∀ r x, |f r x| ≤ C) →
    Tendsto (fun r => mean (P (φ r) r) (f r)-mean (q r) (f r)) atTop (𝓝 0) := by
  have he (r : ℕ) : ∃ k : ℕ, r ≤ k ∧ ∑ x, |P k r x-q r x| ≤ 1/((r:ℝ)+1) := by
    have hh : Tendsto (fun k => ∑ x, |P k r x-q r x|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero,sum_const_zero] using
        tendsto_finset_sum (univ : Finset (A r))
          (fun x _ => ((tendsto_pi_nhds.mp (h r) x).sub_const (q r x)).abs)
    obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop r).and
      (hh.eventually (gt_mem_nhds (show 0 < 1/((r:ℝ)+1) by positivity)))).exists
    exact ⟨k,hk,le_of_lt hk'⟩
  choose φ hφ hφ' using he
  refine ⟨φ,tendsto_atTop_mono hφ tendsto_id,?_⟩
  intro f C hc hf
  have hz : Tendsto (fun r : ℕ => 1/((r:ℝ)+1)*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C
  refine squeeze_zero_norm (fun r => ?_) hz
  rw [Real.norm_eq_abs,mean,mean,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hφ' r) hc)
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf r x) (abs_nonneg _)

theorem finite_integral {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (a : Ω → I)
    (ha : ∀ i, MeasurableSet {ω | a ω = i}) (f : I → ℝ) :
    mean (fun i => (ν {ω | a ω = i}).toReal) f = ∫ ω, f (a ω) ∂ν := by
  let g := fun i : I => Set.indicator {ω | a ω = i} (fun _ => f i)
  have he (ω : Ω) : f (a ω) = ∑ i, g i ω := by
    simp [g,Set.indicator]
  simp_rw [he]
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro i _
    rw [show g i = Set.indicator {ω | a ω = i} (fun _ => f i) by rfl,
      integral_indicator (ha i), setIntegral_const,smul_eq_mul]
    rfl
  · intro i _
    exact (integrable_const (f i)).indicator (ha i)

end
end Transition.Band
#print axioms Transition.Band.diagonal_frequency
#print axioms Transition.Band.finite_integral
