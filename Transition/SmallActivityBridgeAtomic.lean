import Transition.SmallActivityBridgeWeakCode
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open MeasureTheory
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

def push (p : Ω → ℝ) (x : Ω → V → Bool) :=
  ∑ w, ENNReal.ofReal (p w) • Measure.dirac (x w)

theorem push_prob (hp : IsProbability p) (x : Ω → V → Bool) :
    IsProbabilityMeasure (push p x) := by
  constructor
  simp only [push,Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i),hp.2,ENNReal.ofReal_one]

theorem push_integral [Countable V] (hp : IsProbability p) (x : Ω → V → Bool)
    (f : (V → Bool) → ℝ) :
    (∫ t, f t ∂push p x) = mean p (fun w => f (x w)) := by
  rw [push,integral_finset_sum_measure]
  · exact sum_congr rfl fun w _ => by
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp.1 w),smul_eq_mul]
  intro w _
  exact integrable_dirac.smul_measure ENNReal.ofReal_ne_top

theorem finite_subseq [Countable V] {W : ℕ → Type} [∀ i, Fintype (W i)]
    (p : ∀ i, W i → ℝ) (hp : ∀ i, IsProbability (p i))
    (x : ∀ i, W i → V → Bool) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure (V → Bool), IsProbabilityMeasure ν ∧
    ∀ f : (V → Bool) → ℝ, Continuous f →
      Tendsto (fun i => mean (p (φ i)) (fun w => f (x (φ i) w))) atTop
        (𝓝 (∫ t, f t ∂ν)) := by
  obtain ⟨φ,hφ,ν,hν,h⟩ := weak_code_subseq (fun i => push (p i) (x i))
    (fun i => push_prob (hp i) (x i))
  exact ⟨φ,hφ,ν,hν,fun f hf => (h f hf).congr fun i => push_integral (hp _) _ _⟩

end
end Transition.Table
#print axioms Transition.Table.finite_subseq