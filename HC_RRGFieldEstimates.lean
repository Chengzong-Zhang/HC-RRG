import Transition.SmallActivitySemantic81
import Transition.SmallActivitySemantic151

namespace HC_RRG

open Classical Filter Finset P8Hardcore Transition
open scoped Topology

noncomputable section

/-- Hexagon Theorem E.1. The inherited sparsity scale is the size of the
host, including when the field lives on a smaller induced graph. -/
theorem sparseSupport :
    ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∃ (c η : ℝ) (R : ℕ), 0 < c ∧ 0 < η ∧ 2 ≤ R ∧
        ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) (G : Graph n),
            (∀ i, (univ.filter (G.Adj i)).card ≤ d) →
            Native81.spatial G R → Native81.sparse G η (ρ * n) →
            ∀ (m : ℕ) (embed : Fin m → Fin n), Function.Injective embed →
              ∀ u : Fin m → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
                ∀ ω : Fin m → State (G.comap embed) → ℝ,
                  (∀ X, ((univ.filter fun i => Available (G.comap embed) X i ∧
                    ω i X ≠ 0).card : ℝ) ≤ δ * n) →
                  c * Native91.energy (G.comap embed) u ω ≤ Native91.quadratic (G.comap embed) u ω := by
  intro d hd a ha ha'
  obtain ⟨c, η, R, hc, hη, hR, h⟩ := theorem81_semantic_proved d hd a ha ha'
  refine ⟨c, η, R, hc, hη, hR, ?_⟩
  intro ρ hρ
  obtain ⟨δ, hδ, hHost⟩ := h ρ hρ
  refine ⟨δ, hδ, ?_⟩
  intro n G hdeg hBall hSparse m embed hEmbed
  exact (hHost n G hdeg hBall hSparse).2 m embed hEmbed

/-- Hexagon Lemma G.1 for the normalized positive Euler solutions. Both
normalized second-order terms tend to zero on the same sequence. -/
theorem eulerRegularity (d : ℕ) (hd : 3 ≤ d) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
      ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (a α : ℕ → ℝ)
        (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
        Tendsto α atTop (𝓝 0) →
        (∀ᶠ k in atTop, Native151.data (G k) (a k) (f k) d (α k) (t k)) →
          let A := fun k => Native151.D (G k) (a k) (f k)
          (∀ᶠ k in atTop,
            (∀ X i (hi : Available (G k) X i),
              let Y := insertState (G k) X i hi
              lower ≤ f k Y / f k X ∧ f k Y / f k X ≤ upper ∧
                |t k Y - t k X| ≤ upper * α k) ∧
            (∀ X, |t k X| ≤ upper * n k * α k) ∧
            Native151.J (G k) (a k) (f k) ≤ upper * A k) ∧
          Tendsto (fun k =>
            Native151.D (G k) (a k) (fun X => f k X * Real.sqrt (Native151.Q (G k) (a k) (f k) X)) /
              ((n k : ℝ) * A k)) atTop (𝓝 0) ∧
          Tendsto (fun k => Native151.second (G k) (a k) (f k) / ((n k : ℝ) * A k))
            atTop (𝓝 0) :=
  lemma151_semantic_proved d hd

end
end HC_RRG

#print axioms HC_RRG.sparseSupport
#print axioms HC_RRG.eulerRegularity
