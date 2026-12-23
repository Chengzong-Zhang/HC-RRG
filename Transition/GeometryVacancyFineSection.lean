import Transition.GeometryVacancyFineStrict
import Transition.GeometryVacancyFineTree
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

theorem saturation_whp : ∀ᶠ d in atTop, ∃ E, WithHighProbabilityDegree d E ∧
    GraphSequenceProperty d E (fun {V₁} T v ν l =>
      l ≤ exp (5*log (L d)/L d) → ¬TreeMarkovLaw T d ν l →
      0.999 ≤ l ∧ 0.4995 ≤ l/(1+l) ∧ l/(1+l) ≤ 0.5001 ∧
      ∃ (N : V₁ → Fin d → V₁) (φ : ℕ → ℕ) (x : (V₁ → Bool) → Band.Star d),
        TreePorts T N ∧ StrictMono φ ∧ Measurable x ∧
        (∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (x ω))) ∧
        (∀ᵐ ω ∂ν, Aligned l (x ω)) ∧ (∫ ω, (x ω).1 ∂ν) = (ν {ω | ω v = true}).toReal ∧
        ∀ s, Scale d s → ∀ a, power d (-β)/2 ≤ a → a ≤ power d (-β) →
        Bounds d (l/(1+l)) s 1 (d*limitTest x ν 0.35 false) (d*limitTest x ν a false)
          (d*limitTest x ν 0.35 true) (d*limitTest x ν a true)) := by
  filter_upwards [regime_eventually,fine_ready,event_whp,entry_whp] with d r h he he'
  refine ⟨_,joint_event he he',?_⟩
  intro V _ T v ht hreg m F hg σ a ν hν ha l hlow hG hu hne
  obtain ⟨h₁,h₂,h₃,ψ,x,p,hψ,hp,N,φ,hN,hφ,hlim⟩ :=
    tree r ht hreg (hg.mono fun _ hk => hk.1) ha hlow hu hG hne
  refine ⟨h₁,h₂,h₃,N,φ,x,hN,hφ,hp.measurable,hlim,hp.aligned,hp.occupancy,?_⟩
  intro s hs a ha ha'
  exact strict h.1 h.2 hs hp h₂ h₃
    ((hψ.eventually hg).mono fun _ hk => ⟨hk.2,hk.1.2.2⟩) ha ha'

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.saturation_whp

