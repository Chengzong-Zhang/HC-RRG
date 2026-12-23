import Transition.GeometryVacancyFineRamp
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N' : V → Fin d → V} {v : V}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {p' : ∀ k, Fin (m k) → ℝ}
  {x : (V → Bool) → Band.Star d}
variable {a j : ℝ}

def stages : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem stages_nonempty : stages.NeBot := by
  rw [neBot_iff]
  intro h
  have hh : ∀ᶠ _r in (atTop : Filter ℕ), ∀ᶠ _k in (atTop : Filter ℕ), False :=
    show ∀ᶠ _ in stages, False by rw [h]; simp
  exact hh.exists.choose_spec.exists.choose_spec

theorem stages_fst : Tendsto Prod.fst stages atTop :=
  tendsto_fst.mono_left curry_le_prod

theorem stages_snd : Tendsto Prod.snd stages atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem stages_limit {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {z : ℝ}
    (hf : ∀ r, Tendsto (f r) atTop (𝓝 (g r))) (hg : Tendsto g atTop (𝓝 z)) :
    Tendsto (fun u => f u.1 u.2) stages (𝓝 z) := by
  intro s hs
  exact eventually_curry_iff.mpr ((hg.eventually (eventually_eventually_nhds.mpr hs)).mono
    fun r hr => hf r hr)

def test (w : Bool) (z : ℝ) := if w then z else 1

theorem test_unit (w : Bool) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ test w z ∧ test w z ≤ 1 := by
  cases w
  · exact ⟨zero_le_one,le_rfl⟩
  · exact hz

def limitTest (x : (V → Bool) → Band.Star d) (ν : Measure (V → Bool)) (a : ℝ) (w : Bool) :=
  ∫ ω, (if a < (x ω).1 then (1:ℝ) else 0)*test w (x ω).1 ∂ν

theorem ramp_law (ha : 0 < a) (hj : 0 ≤ j) (w : Bool)
    (h : ProjectLaw p' ν x) (hx : Measurable x)
    (hu : ∀ᵐ ω ∂ν, (x ω).1 ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun u : ℕ × ℕ => rateAvg (fun i =>
      ramp a j u.1 (p' u.2 i)*test w (p' u.2 i))) stages (𝓝 (limitTest x ν a w)) := by
  let f := fun (r : ℕ) z => ramp a j r z*test w z
  have hf (r : ℕ) : Continuous (f r) := by unfold f ramp test; cases w <;> simp only [if_true,
    Bool.false_eq_true,if_false] <;> fun_prop
  apply stages_limit (f:=fun r k => rateAvg (f r ∘ p' k))
    (g:=fun r => ∫ ω, f r (x ω).1 ∂ν)
  · intro r
    apply h (f r) (r/a+1) (hf r) (by positivity)
    intro s hs t ht
    have h₁ := ramp_lip ha j r s t
    cases w
    · simpa [f,test,add_mul] using h₁.trans (le_add_of_nonneg_right (abs_nonneg (s-t)))
    change |ramp a j r s*s-ramp a j r t*t| ≤ _
    rw [show ramp a j r s*s-ramp a j r t*t =
      (ramp a j r s-ramp a j r t)*s + ramp a j r t*(s-t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg (ramp_unit a j r t).1,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hs.2).trans h₁)
      (mul_le_of_le_one_left (abs_nonneg _) (ramp_unit a j r t).2)
  · refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => ((hf k).measurable.comp hx.fst).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro k
      filter_upwards [hu] with ω hw
      have ht := test_unit w hw
      have hr := ramp_unit a j k (x ω).1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.1 ht.1)]
      exact mul_le_one₀ hr.2 ht.1 ht.2
    · exact Eventually.of_forall fun ω => (ramp_limit ha hj (x ω).1).mul_const _

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.ramp_law
