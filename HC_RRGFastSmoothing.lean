import Transition.PaperProof
import Transition.FixedActivitySemantic
import Transition.SmallActivitySemantic142
import Transition.SmallActivityLemma161

namespace HC_RRG

open Classical Filter Finset P8Hardcore Transition

noncomputable section

/-- Hexagon Theorem F.4. One graph event controls every legal insertion form
and the discrete uniform-site heat-bath gap throughout the fast interval. -/
theorem finiteGraphCoercivity :
    ∀ᶠ d : ℕ in atTop, ∃ c : ℝ, 0 < c ∧
      Native11.graphEvent d (fun n G =>
        ∀ s bStar : ℝ, Native192.base d s → Native192.turn d s bStar →
          ∀ activity : ℝ, 1 / (2 * (d : ℝ)) ≤ activity →
            activity ≤ Real.exp (bStar - (d : ℝ) ^ (-0.24 : ℝ)) →
              (∀ ω : Fin n → State G → ℝ,
                c * Native91.energy G (fun _ => activity) ω ≤
                  Native91.quadratic G (fun _ => activity) ω) ∧
              c / ((1 + 1.05) * (n : ℝ)) ≤ Native142.discrete G activity) := by
  filter_upwards [theorem142_semantic_proved] with d hd
  obtain ⟨c, hc, h⟩ := hd
  refine ⟨c, hc, Native11.graphEvent_mono (P := fun _ G => Native142.simultaneous G d c) h ?_⟩
  intro n G hG s bStar hs hStar a ha hu
  exact hG s bStar hs (Relaxed.Native51.critical_one.mp hStar) a ha hu

/-- Hexagon Lemma G.2. The exterior fiber fixes exactly the spins off B.
The constants are uniform over the graph, activities, region, and observable. -/
theorem smoothing (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (R₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : Graph n) (u : Fin n → ℝ), (∀ i, (univ.filter (G.Adj i)).card ≤ d) →
        (∀ i, a ≤ u i ∧ u i ≤ 1.05) → ∀ B : Finset (Fin n), Native161.per_component G B →
          ∀ h : State G → ℝ,
            Native161.energy G u univ (fun X =>
              let fiber := univ.filter (fun Y : State G => Y.val \ B = X.val \ B)
              Real.sqrt ((∑ Y ∈ fiber, Native91.law G u Y * h Y ^ 2) /
                ∑ Y ∈ fiber, Native91.law G u Y)) ≤
              Native161.energy G u Bᶜ h + ε * Native161.energy G u B h +
                C * Native161.energy G u (Native161.boundary G B R₀) h :=
  lemma161_semantic_proved d hd a ha ha' ε hε

end
end HC_RRG

#print axioms HC_RRG.finiteGraphCoercivity
#print axioms HC_RRG.smoothing
