import Transition.GeometryVacancyFieldTailJensen

namespace Transition.Band
noncomputable section
open Classical MeasureTheory

/-- The two Jensen comparisons and the entropy-to-L¹ step on the same
tail occupation field of an ordinary regular tree. -/
def TailExteriorAnalytic : Prop :=
  ∀ (V : Type) (T : SimpleGraph V) (d : ℕ), T.IsTree →
    (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
    ∀ l : ℝ, 0 < d → 0 < l → TreeGibbs T ν l →
    ∃ (ports : V → Fin d → V) (p : V → (V → Bool) → ℝ), TreePorts T ports ∧
      (∀ v, TailPosterior ports ν v (p v)) ∧
      ∀ (v : V) (τ cap : ℝ), 0 < cap →
        let r := fun ω => if τ < p v ω then 0 else
          min cap (∏ j, (1 - if τ < p (ports v j) ω then p (ports v j) ω else 0))
        let m := fun ω => if τ < p v ω then 0 else p v ω
        let R₀ := (d:ℝ)*(∫ ω, r ω ∂ν)
        let M := (d:ℝ)*(∫ ω, m ω ∂ν)
        0 < R₀ → 0 < M →
        let m' := fun ω => M*(r ω/R₀)
        Real.log (l*R₀/M) ≤ (d:ℝ)*∫ ω, (r ω/R₀)*Real.log (l*r ω/m ω) ∂ν ∧
          (d:ℝ)*(∫ ω, m ω*Real.log (l*r ω/m ω) ∂ν) ≤ M*Real.log (l*R₀/M) ∧
          ((d:ℝ)*∫ ω, |m' ω-m ω| ∂ν)^2 ≤
            M*((d:ℝ)*∫ ω, (m' ω-m ω)*Real.log (l*r ω/m ω) ∂ν)

theorem tail_exterior_analytic_proved : TailExteriorAnalytic := by
  intro V T d hT hreg ν hν l hd hl hG
  obtain ⟨ports,hports,b,hb⟩ := regular_tree_shape hT hd hreg
  obtain ⟨p,hp,ha⟩ := ((hports.gibbs_iff.mp hG).balls hb hl.le).posterior_field hd hl
  refine ⟨ports,p,hports,hp,?_⟩
  intro v τ cap hcap
  simpa only [lowExteriorWeight,upper,lower] using
    (tail_exterior_jensen v p hl hd (τ:=τ) hcap hp (ha v))

end
end Transition.Band

#print axioms Transition.Band.tail_exterior_analytic_proved
