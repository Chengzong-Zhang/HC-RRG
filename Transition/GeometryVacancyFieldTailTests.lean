import Transition.GeometryVacancyFieldTailWeighted
import Transition.GeometryVacancyFieldTailTestBounds
import Transition.GeometryVacancyFieldDistance

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy
open scoped Topology

/-- The three inequalities of the exterior test, with one posterior field
and one normalization for the two Jensen inequalities and the L¹ bound. -/
def TailExteriorTests {V : Type} {d : ℕ} (N : V → Fin d → V) (v : V)
    (ν : Measure (V → Bool)) (p : V → (V → Bool) → ℝ) (β l τ cap : ℝ) : Prop :=
  let r := lowExteriorWeight N v p τ cap
  let m := fun ω => lower τ (p v ω)
  let R₀ := (d:ℝ) * ∫ ω, r ω ∂ν
  let M := (d:ℝ) * ∫ ω, m ω ∂ν
  let q := fun ω => r ω / R₀
  let m' := fun ω => M * q ω
  let g := fun ω => log (l * r ω / m ω)
  (log (l * R₀ / M) ≤ (d:ℝ) * (∫ ω, q ω * g ω ∂ν) ∧
    (d:ℝ) * (∫ ω, q ω * g ω ∂ν) ≤ M + Field.radius d β) ∧
  M^2 - Field.radius d β ≤ M * log (l * R₀ / M) ∧
  (d:ℝ) * ∫ ω, |m' ω - m ω| ∂ν ≤ power d (-β/5)

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V} {a : Forward N}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (σ k)}
  {β l τ cap : ℝ} {hl₀ : 0 ≤ l}

/-- Transfer the three weighted cut tests to this posterior and apply the
logarithmic score estimates. The clipping budget is for this same cap. -/
theorem GibbsBalls.tail_exterior_tests (h : GibbsBalls a ν l hl₀)
    (hc : CoverLimit N v c ν id) (wide : Field.Wide d β)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hτ : τ ≤ power d (-β))
    (hcap : trunc d β ≤ cap)
    (hpos : ∀ᶠ k in atTop, 0 < n k)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    (hcut : ∀ᶠ k in atTop, CriticalCut 1000 (tiny d β) d (F k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω))
    (hnon : ∀ w ∈ radius N 2 v, ∀ᵐ ω ∂ν, p w ω ≠ τ) :
    let R₀ := (d:ℝ) * ∫ ω, lowExteriorWeight N v p τ cap ω ∂ν
    let M := (d:ℝ) * ∫ ω, lower τ (p v ω) ∂ν
    0 < R₀ → 0 < M → M ≤ 2 * L d → 2 * L d * cap ≤ power d (-β) * R₀ →
    (d:ℝ) * ∫ ω, tailClippingIndicator N v p τ cap ω ∂ν ≤ L d^2 →
    TailExteriorTests N v ν p β l τ cap := by
  intro R₀ M hR₀ hM hMmax hnorm hclip
  have hb (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le, (hw.equation hl).2.1.trans hθ⟩
  have hcap₀ : 0 ≤ cap := (rpow_nonneg wide.toReady.hp.le _).trans hcap
  have ht := h.tail_exterior_weighted_tests hc wide.toReady hpos hreg hcut p hp hb hnon
    hτ hcap₀ hR₀ hM.le hMmax hnorm
  let r := lowExteriorWeight N v p τ cap
  let m := fun ω => lower τ (p v ω)
  let q := fun ω => r ω / R₀
  let m' := fun ω => M * q ω
  have htest (x : (V → Bool) → ℝ) (hx : x = q ∨ x = m' ∨ x = m) :
      |(d:ℝ) * (∫ ω, x ω * tailLowRow N v p τ ω ∂ν) -
        ((d:ℝ) * ∫ ω, x ω ∂ν) * M| ≤ 4004 * tiny d β * L d^2 := by
    rcases hx with rfl|rfl|rfl
    · simpa only [tailLowRow, q, r, one_mul] using ht (some 1) (by simp)
    · exact ht (some M) (by simp [M])
    · exact ht none (by simp)
  exact tail_exterior_J_l1_of_cut v p wide hl hl' hτ hcap hp (ha v)
    hR₀ hM hMmax hnorm htest hclip

omit [IsProbabilityMeasure ν] in
/-- The normalized exterior distance uses the same M and clipped R₀
as the exterior tests. -/
theorem TailExteriorTests.distance (wide : Field.Wide d β) (hl : 0 < l)
    (p : V → (V → Bool) → ℝ) (ht : TailExteriorTests N v ν p β l τ cap)
    {B x : ℝ} (hx : Field.exterior d (log l) B x) :
    let R₀ := (d:ℝ) * ∫ ω, lowExteriorWeight N v p τ cap ω ∂ν
    let M := (d:ℝ) * ∫ ω, lower τ (p v ω) ∂ν
    0 < R₀ → 0 < M → M ≤ 2 * L d →
    |R₀ / ((d:ℝ)*exp (-B)) - 1| ≤ 7 * power d (-β/3) →
    |M-x| ≤ power d (-β/5) := by
  intro R₀ M hR₀ hM hMmax hr
  exact Field.exterior_distance wide hl hM hMmax hR₀ hx hr
    (ht.1.1.trans ht.1.2) ht.2.1

end
end Transition.Band

#print axioms Transition.Band.GibbsBalls.tail_exterior_tests
#print axioms Transition.Band.TailExteriorTests.distance
