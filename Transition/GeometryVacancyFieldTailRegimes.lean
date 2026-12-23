import Transition.GeometryVacancyFieldTailTests
import Transition.GeometryVacancyFieldTailMass

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy
open scoped Topology

/-- Actual-tail tests in the two manuscript regimes and the resulting
distance estimate in the clipped regime. The size hypotheses are the
ones used for the finite vacancy estimates. -/
def TailExteriorRegimes : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V} {a : Forward N}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
    {c : ∀ k, RandomCover N v (F k) (σ k)}
    {β l τ : ℝ} {hl₀ : 0 ≤ l},
    GibbsBalls a ν l hl₀ → CoverLimit N v c ν id → Field.Wide d β →
    0 < l → l ≤ 1.05 → 0 < τ → τ ≤ power d (-β) →
    (∀ᶠ k in atTop, 0 < n k) →
    (∀ k i, ((F k).neighborSet i).ncard = d) →
    (∀ᶠ k in atTop, CriticalCut 1000 (tiny d β) d (F k)) →
    (∀ᶠ k in atTop, Vacancy.Claim d β (n k) (F k)) →
    ∀ p : V → (V → Bool) → ℝ,
      (∀ w, TailPosterior N ν w (p w)) →
      (∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω)) →
      (∀ w ∈ radius N 2 v, ∀ᵐ ω ∂ν, p w ω ≠ τ) →
      let S := (d:ℝ) * ∫ ω, (if τ < p v ω then (1:ℝ) else 0) ∂ν
      let B := (d:ℝ) * ∫ ω, upper τ (p v ω) ∂ν
      let M := (d:ℝ) * ∫ ω, lower τ (p v ω) ∂ν
      0 < M → M ≤ 2 * L d →
      (S < 5 * L d * power d β → B < 0.985 * L d →
        TailExteriorTests N v ν p β l τ 1) ∧
      (S < 10 * L d → 0.985 * L d ≤ B → B ≤ (1+β/5) * L d →
        TailExteriorTests N v ν p β l τ (trunc d β) ∧
        ∀ x, Field.exterior d (log l) B x → |M-x| ≤ power d (-β/5))

theorem tail_exterior_regimes_proved : TailExteriorRegimes := by
  intro V d N v a ν hν n F σ c β l τ hl₀ h hc wide hl hl' hτ₀ hτ hpos hreg hcut hclaim
    p hp ha hnon S B M hM hMmax
  have hv : v ∈ radius N 2 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 2 v :=
    in_radius N 1 v j (by simp [radius])
  have hb (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le, (hw.equation hl).2.1.trans hθ⟩
  obtain ⟨φ, _, hφ⟩ := h.tail_common_sites (radius N 2 v) p hp hb
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop
      (𝓝 (p v ω, fun j => p (N v j) ω)) := by
    filter_upwards [hφ] with ω hw
    exact (hw v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw (N v j) (hn j))
  have hno : ∀ᵐ ω ∂ν, Nonatom τ (p v ω, fun j => p (N v j) ω) := by
    filter_upwards [hnon v hv, ae_all_iff.mpr fun j => hnon (N v j) (hn j)] with ω hω hj
    exact ⟨hω,hj⟩
  have hmass := hc.tail_vacancy_regimes a.rev wide hl hl' hτ₀ p
    (fun k => 2*φ k+2) hp (ha v) hlim hno hpos hclaim
  have htrunc : trunc d β ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos wide.toReady.one (by linarith [wide.toReady.pos])
  refine ⟨?_,?_⟩
  · intro hS hB
    obtain ⟨_, hR, hnorm, hclip⟩ := hmass.1 hS hB
    apply h.tail_exterior_tests hc wide hl hl' hτ htrunc hpos hreg hcut p hp ha hnon hR hM hMmax hnorm
    rw [hclip]
    positivity
  · intro hS hB hB'
    obtain ⟨hrelative, hclip, _, hR, hnorm⟩ := hmass.2.1 hS hB hB'
    have htest := h.tail_exterior_tests hc wide hl hl' hτ
      (cap:=trunc d β) le_rfl hpos hreg hcut p hp ha hnon hR hM hMmax hnorm hclip
    exact ⟨htest, fun x hx => htest.distance wide hl p hx hR hM hMmax hrelative⟩

end
end Transition.Band

#print axioms Transition.Band.tail_exterior_regimes_proved
