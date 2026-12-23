import Transition.RateCoverMean

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory P8Hardcore
open scoped Topology
variable {V : Type} {d n : ℕ} {N : V → Fin d → V} {v : V}
  {G : SimpleGraph (Fin n)} {s : Fin n → Bool}

theorem RandomCover.spin_measurable (c : RandomCover N v G s) :
    Measurable[c.space] (fun w => s ∘ c.proj w) := by
  letI := c.space
  apply measurable_pi_lambda
  intro i A _
  let S : Finset V := {i}
  let j : ↑S := ⟨i,mem_singleton_self i⟩
  have he : (fun w => (s ∘ c.proj w) i) ⁻¹' A =
      ⋃ x : ↑S → Bool, if x j ∈ A then {w | readSpin S (s ∘ c.proj w) = x} else ∅ := by
    ext w
    rw [Set.mem_preimage,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨readSpin S (s ∘ c.proj w),by
        rw [if_pos (show readSpin S (s ∘ c.proj w) j ∈ A from h)]
        exact rfl⟩
    · rintro ⟨x,hx⟩
      split at hx
      · change readSpin S (s ∘ c.proj w) = x at hx
        subst x
        assumption
      · exact False.elim hx
  rw [he]
  apply MeasurableSet.iUnion
  intro x
  split
  · exact c.cylinder S x
  · exact MeasurableSet.empty

def RandomCover.spinLaw (c : RandomCover N v G s) :=
  letI := c.space
  c.law.map (fun w => s ∘ c.proj w)

instance RandomCover.spin_prob (c : RandomCover N v G s) : IsProbabilityMeasure c.spinLaw := by
  letI := c.space
  letI := c.prob
  exact isProbabilityMeasure_map c.spin_measurable.aemeasurable

theorem RandomCover.spin_freq (c : RandomCover N v G s) (S : Finset V) (x : ↑S → Bool) :
    (c.spinLaw (S.restrict ⁻¹' {x})).toReal = c.freq S x := by
  letI := c.space
  have hm : Measurable (readSpin S) := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  change ((c.law.map (fun w => s ∘ c.proj w)) (readSpin S ⁻¹' {x})).toReal = _
  rw [Measure.map_apply c.spin_measurable (hm (measurableSet_singleton x))]
  rfl

/-- For a fixed choice of covering map at each root, averaging any spin
test is exactly a vertex average. -/
theorem RandomCover.root_average (c : RandomCover N v G s)
    (ρ : Fin n → V → Fin n) (hρ : ∀ w, c.proj w = ρ (c.proj w v))
    (F : (V → Bool) → ℝ) :
    (∫ w, F (s ∘ c.proj w) ∂c.law) = (∑ i, F (s ∘ ρ i))/n := by
  letI := c.space
  letI := c.prob
  calc
    _ = ∫ w, F (s ∘ ρ (c.proj w v)) ∂c.law :=
      integral_congr_ae (Eventually.of_forall (fun w => congrArg (fun q => F (s ∘ q)) (hρ w)))
    _ = _ := by
      rw [← finite_integral c.law (fun w => c.proj w v) c.measurable (fun i => F (s ∘ ρ i))]
      simp only [P8Hardcore.mean,c.uniform,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]

theorem CoverLimit.of_spinLaw {m : ℕ → ℕ} {H : ∀ k, SimpleGraph (Fin (m k))}
    {t : ∀ k, Fin (m k) → Bool} {c : ∀ k, RandomCover N v (H k) (t k)}
    {ν : Measure (V → Bool)}
    (ha : ∀ (S : Finset V) (x : ↑S → Bool), Tendsto
      (fun k => ((c k).spinLaw (S.restrict ⁻¹' {x})).toReal) atTop
      (𝓝 (ν (S.restrict ⁻¹' {x})).toReal)) : CoverLimit N v c ν id := by
  constructor
  · intro S x
    have hm : Measurable (readSpin S) := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
    exact hm (measurableSet_singleton x)
  · intro S
    apply tendsto_pi_nhds.mpr
    intro x
    exact (ha S x).congr (fun k => (c k).spin_freq S x)

end
end Transition.Band
#print axioms Transition.Band.CoverLimit.of_spinLaw
#print axioms Transition.Band.RandomCover.root_average
