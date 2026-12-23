import Transition.RateResidualBand
import Transition.EmpiricalCylinderLimit

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory P8Hardcore
open scoped Topology
variable {V : Type} [Countable V] {d : ℕ} {N : V → Fin d → V} {a : Forward N} {v : V}
  {B : ℝ} {z : ℕ → ℝ} {n : ℕ → ℕ} {G : ∀ k, SimpleGraph (Fin (n k))}
  {X : ∀ k, State (G k)}
  {c : ∀ k, RandomCover N v (G k) (fun i => decide (i ∈ (X k).val))}

/-- Uniform-in-activity deterministic conclusion of the residual selection
argument. No limiting law or limiting activity is an input. -/
theorem eventual_of_vanishing (htree : TreeShape a)
    (hd : 0 < d) (hL : 100 ≤ L d) (r : RateHighReady d B)
    (hz : ∀ k, 1 ≤ z k ∧ z k ≤ B)
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ρ : ∀ k, Fin (n k) → V → Fin (n k))
    (hρ : ∀ k w, (c k).proj w = ρ k ((c k).proj w v))
    (hres : ∀ (i : V) (S : Finset V) (x : ↑S → Bool), Tendsto
      (fun k => residualAvg N (z k) (ρ k) (fun j => decide (j ∈ (X k).val)) i S x)
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, L d-22*log (L d)-ε < (d:ℝ)*((X k).val.card/(n k:ℝ)) ∧
      (d:ℝ)*((X k).val.card/(n k:ℝ)) < 2*(z k/(1+z k))*L d+28*log (L d)+ε := by
  by_contra hh
  let good := fun k => L d-22*log (L d)-ε < (d:ℝ)*((X k).val.card/(n k:ℝ)) ∧
    (d:ℝ)*((X k).val.card/(n k:ℝ)) < 2*(z k/(1+z k))*L d+28*log (L d)+ε
  have hfail : ∀ k, ∃ j ≥ k, ¬good j := by
    intro k
    by_contra! he
    exact hh (eventually_atTop.mpr ⟨k,he⟩)
  choose φ hφ hbad using hfail
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨l,hl,χ,hχ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x:=z ∘ φ) (s:=Set.Icc (1:ℝ) B) (fun k => hz _)
  obtain ⟨ψ,hψ,ν,hν,hspin⟩ := Empirical.spin_cylinder_subsequence
    (V:=V) (fun k => (c (φ (χ k))).spinLaw) (fun k => inferInstance)
  let α := φ ∘ χ ∘ ψ
  have hα : Tendsto α atTop atTop := ht.comp (hχ.tendsto_atTop.comp hψ.tendsto_atTop)
  letI := hν
  have ha : CoverLimit (G':=fun k => G (α k)) (n':=n ∘ α)
      (s':=fun k i => decide (i ∈ (X (α k)).val)) N v (fun k => c (α k)) ν id :=
    CoverLimit.of_spinLaw hspin
  have hu := ha.eventual_band (X:=fun k => X (α k)) htree hd hL r hl.1 hl.2
    (hlim.comp hψ.tendsto_atTop) (hα.eventually hg) (fun k => ρ (α k))
    (fun k => hρ (α k)) (fun i S x => (hres i S x).comp hα) hε
  obtain ⟨k,hk⟩ := hu.exists
  exact hbad (χ (ψ k)) hk

end
end Transition.Band
#print axioms Transition.Band.eventual_of_vanishing
