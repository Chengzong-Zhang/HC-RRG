import Transition.RateSpinOccupancy
import Transition.RateCylinderResidual
import Transition.RateSiteGibbs

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory P8Hardcore
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {v : V}
  {l B : ℝ} {z : ℕ → ℝ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {G : ∀ k, SimpleGraph (Fin (n k))}
  {s : ∀ k, Fin (n k) → Bool} {c : ∀ k, RandomCover N v (G k) (s k)}

/-- The average of a finite spin atom residual for a fixed choice of
covering bijections at each possible root. -/
def residualAvg {m : ℕ} (N : V → Fin d → V) (l : ℝ)
    (ρ : Fin m → V → Fin m) (s : Fin m → Bool)
    (i : V) (S : Finset V) (x : ↑S → Bool) :=
  (∑ u, (atom x (s ∘ ρ u) - resample N l i (atom x) (s ∘ ρ u)))/m

theorem CoverLimit.band_of_residual (ha : CoverLimit N v c ν id)
    (htree : TreeShape a) (hd : 0 < d) (hL : 100 ≤ L d) (r : RateHighReady d B)
    (hl : 1 ≤ l) (hlB : l ≤ B) (hz : Tendsto z atTop (𝓝 l))
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ρ : ∀ k, Fin (n k) → V → Fin (n k))
    (hρ : ∀ k w, (c k).proj w = ρ k ((c k).proj w v))
    (hres : ∀ (i : V) (S : Finset V) (x : ↑S → Bool), Tendsto
      (fun k => residualAvg N (z k) (ρ k) (s k) i S x) atTop (𝓝 0)) :
    L d-22*log (L d) ≤ d*(ν {ω | ω v = true}).toReal ∧
      d*(ν {ω | ω v = true}).toReal ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  have hl' := zero_le_one.trans hl
  have hs : CylinderSite N ν l := by
    refine CylinderSite.of_cover_residual ha hz hl' ?_
    intro i S x
    refine (hres i S x).congr (fun k => ?_)
    exact ((c k).root_average (ρ k) (hρ k)
      (fun t => atom x t - resample N (z k) i (atom x) t)).symm
  exact cover_band hd hL r hl hlB hg ha (((hs.single hl').gibbs htree hl').balls htree hl')

theorem CoverLimit.eventual_band {X : ∀ k, State (G k)}
    {c : ∀ k, RandomCover N v (G k) (fun i => decide (i ∈ (X k).val))}
    (ha : CoverLimit N v c ν id) (htree : TreeShape a)
    (hd : 0 < d) (hL : 100 ≤ L d) (r : RateHighReady d B)
    (hl : 1 ≤ l) (hlB : l ≤ B) (hz : Tendsto z atTop (𝓝 l))
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ρ : ∀ k, Fin (n k) → V → Fin (n k))
    (hρ : ∀ k w, (c k).proj w = ρ k ((c k).proj w v))
    (hres : ∀ (i : V) (S : Finset V) (x : ↑S → Bool), Tendsto
      (fun k => residualAvg N (z k) (ρ k) (fun j => decide (j ∈ (X k).val)) i S x)
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, L d-22*log (L d)-ε < (d:ℝ)*((X k).val.card/(n k:ℝ)) ∧
      (d:ℝ)*((X k).val.card/(n k:ℝ)) < 2*(z k/(1+z k))*L d+28*log (L d)+ε := by
  obtain ⟨hlo,hhi⟩ := ha.band_of_residual htree hd hL r hl hlB hz hg ρ hρ hres
  have hu := (((hz.div (tendsto_const_nhds.add hz) (by linarith : 1+l ≠ 0)).const_mul 2).mul_const
    (L d)).add_const (28*log (L d))
  have h₀ := ha.occupation.eventually (lt_mem_nhds (show L d-22*log (L d)-ε <
    d*(ν {ω | ω v = true}).toReal by linarith))
  have h₁ := (ha.occupation.sub hu).eventually_lt_const
    (show d*(ν {ω | ω v = true}).toReal - (2*(l/(1+l))*L d+28*log (L d)) < ε by linarith)
  filter_upwards [h₀,h₁] with k hk hk'
  exact ⟨hk, by simpa only [add_comm ε] using sub_lt_iff_lt_add.mp hk'⟩

end
end Transition.Band
#print axioms Transition.Band.CoverLimit.eventual_band
