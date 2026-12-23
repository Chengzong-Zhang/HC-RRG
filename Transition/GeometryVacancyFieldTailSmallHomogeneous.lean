import Transition.GeometryVacancyFieldTailSmallRigidity
import Transition.GeometryVacancyFieldHomogeneous
import Transition.GeometryVacancyFieldTailWeighted

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

/-- A constant designated tail posterior gives the even-message subsequence
required by the existing full-component Markov-law proof. -/
theorem GibbsBalls.homogeneous_of_constant_posterior {a : Forward N} {l q : ℝ} {hl : 0 ≤ l}
    (h : GibbsBalls a ν l hl) (hc : CoverLimit N v c ν id)
    (ht : TreeShape a) (hreg : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (hq : Field.Reference d l q) (p : V → (V → Bool) → ℝ)
    (hp : ∀ w, TailPosterior N ν w (p w))
    (hb : ∀ w, ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1)
    (he : ∀ᵐ ω ∂ν, p v ω = q) : Field.Homogeneous a v ν l := by
  obtain ⟨φ,hφ,hlim⟩ := h.tail_common_sites {v} p hp hb
  apply Field.homogeneous hc h ht hreg hq
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hlim,he] with ω hw hω
  rw [← hω]
  exact hw v (mem_singleton_self _)

/-- The homogeneous Markov conclusion of the frozen small-high-set
branch, including the original graph spectral event. -/
def TailSmallHomogeneous : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V} {a : Forward N}
    {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
    {c : ∀ k, RandomCover N v (F k) (s k)}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    {l β q τ : ℝ} {hl₀ : 0 ≤ l} {φ : ℕ → ℕ} {x : (V → Bool) → Star d},
    GibbsBalls a ν l hl₀ → TreeShape a → CoverLimit N v c ν id →
    Field.Wide d β → 0 < l → l ≤ 1.05 →
    Field.Reference d l q → power d (-β)/2 ≤ τ → τ ≤ power d (-β) →
    (∀ᶠ k in atTop, 0 < n k) →
    (∀ᶠ k in atTop, CriticalCut 1000 (Field.gamma d β) d (F k)) →
    (∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d) →
    (∀ᶠ k in atTop, UniqueExpansion (β/100) d (n k) (F k)) →
    (∀ᶠ k in atTop, ∀ y : Fin (n k) → ℝ,
      (∑ i, ((∑ j, if (F k).Adj i j then y j else 0)-(d:ℝ)*((∑ j, y j)/(n k:ℝ)))^2)
        ≤ 9*(d:ℝ)*(∑ j, (y j)^2)) →
    Measurable x → (∀ᵐ ω ∂ν, Aligned l (x ω)) → (∀ᵐ ω ∂ν, Nonatom τ (x ω)) →
    StrictMono φ →
    (∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (x ω))) →
    (d:ℝ)*(∫ ω, lower τ (x ω).1 ∂ν) ≤ 2*L d →
    (d:ℝ)*(∫ ω, highIndicator τ (x ω).1 ∂ν) ≤ 2*y d β →
    Field.Homogeneous a v ν l

theorem tail_small_homogeneous_proved : TailSmallHomogeneous := by
  intro V d N v a n F s c ν hν l β q τ hl₀ φ x hg ht hc wide hl hl' hq hτ hτ' hn hcut hreg he
    hF hx ha hno hφ hlim hM hP
  have heq := (tail_small_rigidity_proved hc a.rev wide hl hl' hq hτ hτ' hn hcut hreg he hF
    hx ha hno hlim hM hP).2
  apply Field.homogeneous hc hg ht hreg hq
  refine ⟨φ,hφ,?_⟩
  filter_upwards [heq,hlim] with ω hw hω
  rw [← hw]
  exact hω.fst_nhds

end
end Transition.Band

#print axioms Transition.Band.GibbsBalls.homogeneous_of_constant_posterior
#print axioms Transition.Band.tail_small_homogeneous_proved
