import Transition.GeometryVacancyFineTailHit

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Field.Fine
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V}

/-- The finite data for an extra marked subset, including the joint limit
of the clipped vacancy and the neighbor count of the mark. -/
def FineTailHitApproximation {n : ℕ → ℕ} (G : ∀ k, Graph (n k))
    (v : V) (ν : Measure (V → Bool)) (p : V → (V → Bool) → ℝ) (τ : ℝ)
    (Y : V → (V → Bool) → Bool) : Prop :=
  let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂ν
  let r := lowExteriorWeight N v p τ (Hit.M₀ d)
  let count := fun ω => ∑ j, if Y (N v j) ω = true then (1:ℝ) else 0
  let Q := (d:ℝ)*∫ ω, if Y v ω = true then 1-p v ω else 0 ∂ν
  ∃ (Hf Yf : ∀ k, Finset (Fin (n k))) (w : ∀ k, Fin (n k) → ℝ),
    (∀ᶠ k in atTop, ((Hf k).card:ℝ) ≤ 2*Transition.N (n k) d*L d^4 ∧
      Yf k ⊆ Hf k ∧ (d:ℝ)*(Yf k).card ≤ 3*L d*n k ∧
      (∀ i, 0 ≤ w k i ∧ w k i ≤ 0.5002) ∧ (∀ i ∉ Hf k, w k i = 0) ∧
      0.9999992*L d ≤ Vacancy.mass d (w k) ∧ Vacancy.mass d (w k) ≤ 3*L d) ∧
    Tendsto (fun k => Vacancy.mass d (w k)) atTop (𝓝 B) ∧
    Tendsto (fun k => Hit.unoccupied d (Yf k) (w k)) atTop (𝓝 Q) ∧
    Tendsto (fun k => rateAvg (Hit.R d (G k) (Hf k) (w k))) atTop (𝓝 (∫ ω, r ω ∂ν)) ∧
    Tendsto (fun k => rateAvg (fun i => Hit.R d (G k) (Hf k) (w k) i ^ 2)) atTop
      (𝓝 (∫ ω, (r ω)^2 ∂ν)) ∧
    Tendsto (fun k => rateAvg (fun i => Hit.R d (G k) (Hf k) (w k) i *
        min (degreeInto (G k) (Yf k) i:ℝ) (20*L d))) atTop
      (𝓝 (∫ ω, r ω*min (count ω) (20*L d) ∂ν))

/-- All three hitting scores pass along the same finite approximation of
the posterior and an arbitrary external mark. -/
def FineTailMarkedHit : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
    {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {ν : Measure (V → Bool)}
    {p : V → (V → Bool) → ℝ} {τ : ℝ} {Y : V → (V → Bool) → Bool},
    (∀ᶠ k in atTop, Hit.Claim d (n k) (G k)) →
    FineTailHitApproximation (N:=N) G v ν p τ Y →
    let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂ν
    let r := lowExteriorWeight N v p τ (Hit.M₀ d)
    let count := fun ω => ∑ j, if Y (N v j) ω = true then (1:ℝ) else 0
    let Q := (d:ℝ)*∫ ω, if Y v ω = true then 1-p v ω else 0 ∂ν
    |(d:ℝ)*(∫ ω, r ω ∂ν)-d*exp (-B)| ≤ power d (-0.243) ∧
    (d:ℝ)*∫ ω, (r ω)^2 ∂ν ≤ power d (-0.492) ∧
    (d:ℝ)*exp (-B)*Q-power d (-0.243) ≤
      (d:ℝ)*∫ ω, r ω*min (count ω) (20*L d) ∂ν

theorem fine_tail_marked_hit_proved : FineTailMarkedHit := by
  intro V d N v n G ν p τ Y hc ha B r count Q
  obtain ⟨Hf,Yf,w,hfin,hB,hQ,hR,hR₂,hHit⟩ := ha
  have hs : ∀ᶠ k in atTop, Hit.Scores d (G k) (Hf k) (Yf k) (w k) := by
    filter_upwards [hc,hfin] with k hk hf
    obtain ⟨hS,hY,hT,hw,hs,hlo,hhi⟩ := hf
    exact hk.2 _ _ _ hS hY hT hw hs hlo hhi
  have he : Tendsto (fun k => (d:ℝ)*exp (-Vacancy.mass d (w k))) atTop (𝓝 ((d:ℝ)*exp (-B))) :=
    ((continuous_exp.tendsto (-B)).comp hB.neg).const_mul _
  exact ⟨le_of_tendsto (((hR.const_mul (d:ℝ)).sub he).abs) (hs.mono fun _ hk => hk.1),
    le_of_tendsto (hR₂.const_mul (d:ℝ)) (hs.mono fun _ hk => hk.2.1),
    le_of_tendsto_of_tendsto ((he.mul hQ).sub_const _) (hHit.const_mul (d:ℝ))
      (hs.mono fun _ hk => hk.2.2)⟩

end
end Transition.Band

#print axioms Transition.Band.fine_tail_marked_hit_proved
