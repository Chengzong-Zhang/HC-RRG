import Transition.GeometryVacancyFieldTailDefectMean

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real Finset Field
open scoped Topology

/-- The signed defect display `cr:defect` in the exact Gibbs tail field,
for a finite-cylinder limit of uniform-root covers of regular graphs. -/
def TailDefectSemantic : Prop :=
  ∀ (V : Type) (T : SimpleGraph V) (o : V) (d : ℕ),
    T.IsTree → (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
    (∀ᶠ k in atTop, ∀ i, ((G k).neighborSet i).ncard = d) →
    ∀ (s : ∀ k, Fin (n k) → Bool) (c : ∀ k, GraphCover T o (G k) (s k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν → WeakSpinLimit c ν →
    ∀ (l β τ : ℝ), 0 < l → l ≤ 1.05 → Wide d β → TreeGibbs T ν l →
    (d:ℝ)^(-β)/2 ≤ τ → τ ≤ (d:ℝ)^(-β) →
      ∃ (ports : V → Fin d → V) (p : (V → Bool) → Star d) (q : ℝ), TreePorts T ports ∧
        (0 < q ∧ q < 1/2 ∧ z l q = d*phi q q) ∧
        (∀ i : Option (Fin d), TailPosterior ports ν (site ports o i) (fun ω => coord (p ω) i)) ∧
        let low := fun u => if τ < u then 0 else phi q u - phi q q
        let high := fun u => if τ < u then phi q u - phi q q else 0
        let r := fun ω => low (p ω).1
        let Ar := fun ω => ∑ j, low ((p ω).2 j)
        let Ab := fun ω => ∑ j, high ((p ω).2 j)
        let D := ∫ ω, |r ω| * |z l (p ω).1-z l q| ∂ν
        D ≤ -(∫ ω, r ω*Ar ω ∂ν) - (∫ ω, r ω*Ab ω ∂ν) ∧
          -(∫ ω, r ω*Ar ω ∂ν) - (∫ ω, r ω*Ab ω ∂ν) ≤
            -(∫ ω, r ω*Ar ω ∂ν) +
              10*Real.log d*(∫ ω, if τ < (p ω).1 then (1:ℝ) else 0 ∂ν)

theorem tail_defect_semantic_proved : TailDefectSemantic := by
  intro V T o d hT hreg n G hg s c ν hν hc l β τ hl hl' w hG hτ₀ hτ₁
  change power d (-β)/2 ≤ τ at hτ₀
  change τ ≤ power d (-β) at hτ₁
  obtain ⟨N,hN,b,hb⟩ := regular_tree_shape hT w.hd hreg
  obtain ⟨q,hq⟩ := reference_exists w.hd hl
  obtain ⟨_,hq₁,hq₂⟩ := reference_scale w hl hl' hq
  have hτ : q ≤ τ := hq₁.trans hτ₀
  have hsmall : power d (-β) ≤ Vacancy.tiny d β :=
    rpow_le_rpow_of_exponent_le w.one (by linarith [w.pos])
  have hτ' : τ ≤ 0.01 := by linarith [hτ₁,hsmall,w.negligible]
  have hz : z l q ≤ 5*L d := by linarith [hq₂,w.hL]
  have hc' : CoverLimit N o (fun k => (c k).toCover hN) ν id :=
    ⟨read_measurable,fun S => tendsto_pi_nhds.mpr (hc.cylinder S)⟩
  obtain ⟨p,hp,he⟩ := ((hN.gibbs_iff.mp hG).balls hb hl.le).empirical_tail_defect hc' hg w.hd hl hl' hq hτ hτ' hz
  exact ⟨N,p,q,hN,hq,hp,he⟩

end
end Transition.Band
#print axioms Transition.Band.tail_defect_semantic_proved
