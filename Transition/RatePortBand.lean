import Transition.RateApprox
import Transition.RatePort

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory Empirical
open scoped Topology
variable {d : ℕ} {τ l B : ℝ} {n : ℕ → ℕ} {G : ∀ k, Graph (n k)}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- All finite-cylinder probabilities of the empirical port process converge. -/
def PortLimit (G : ∀ k, Graph (n k)) (ports : ∀ k, Fin (n k) → Fin d → Fin (n k))
    (X : ∀ k, State (G k)) (ν : Measure Ω) (a : ∀ r, Ω → PortPattern d r) :=
  (∀ r i, MeasurableSet {ω | a r ω = i}) ∧
  ∀ r, Tendsto (fun k => empiricalPattern (G k) (ports k) (X k) r)
    atTop (𝓝 (fun i => (ν {ω | a r ω = i}).toReal))

theorem port_approx
    (ports : ∀ k, Fin (n k) → Fin d → Fin (n k)) (hp : ∀ k, Ports (G k) (ports k))
    (X : ∀ k, State (G k)) (a : ∀ r, Ω → PortPattern d r)
    (hl : PortLimit G ports X ν a)
    (f : ∀ r, PortPattern d r → ℝ) (hf : ∀ r i, 0 ≤ f r i ∧ f r i ≤ 1)
    (R : ℕ → ℕ) (x : Ω → Star d) (hx : Measurable x)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun r => factorStar (f (R r)) (a (R r+1) ω)) atTop (𝓝 (x ω)))
    (ht : ∀ᵐ z ∂ν.map x, Nonatom τ z) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Approx (n:=n ∘ φ) (fun k => G (φ k))
        (fun k => f (R k) ∘ portPattern (G (φ k)) (ports (φ k)) (R k) (X (φ k))) τ (ν.map x) := by
  exact diagonal_approx (A:=fun r => PortPattern d (R r+1)) (G:=G)
    (fun k r => empiricalPattern (G k) (ports k) (X k) (R r+1))
    (fun r => a (R r+1)) (fun r => hl.1 (R r+1)) (fun r => hl.2 (R r+1))
    (fun r => factorStar (f (R r))) (fun r _ => ⟨hf (R r) _,fun _ => hf (R r) _⟩)
    x hx hlim ht (fun k r => f (R r) ∘ portPattern (G k) (ports k) (R r) (X k))
    (fun k r => (hp k).mean (X k) (f (R r)) τ)

theorem port_band (hd : 0 < d) (hL : 100 ≤ L d)
    (r : RateHighReady d B) (hl : 1 ≤ l) (hlB : l ≤ B)
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ports : ∀ k, Fin (n k) → Fin d → Fin (n k)) (hp : ∀ k, Ports (G k) (ports k))
    (X : ∀ k, State (G k)) (a : ∀ r, Ω → PortPattern d r)
    (ha : PortLimit G ports X ν a)
    (f : ∀ r, PortPattern d r → ℝ) (hf : ∀ r i, 0 ≤ f r i ∧ f r i ≤ 1)
    (R : ℕ → ℕ) (x : Ω → Star d) (hx : Measurable x)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun r => factorStar (f (R r)) (a (R r+1) ω)) atTop (𝓝 (x ω)))
    (he : ∀ᵐ y ∂ν.map x, TreeEquation l y) :
    L d-22*log (L d) ≤ d*(∫ ω, (x ω).1 ∂ν) ∧
      d*(∫ ω, (x ω).1 ∂ν) ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  letI : IsProbabilityMeasure (ν.map x) := isProbabilityMeasure_map hx.aemeasurable
  obtain ⟨τ,ht,ht',ht₀⟩ := choose_threshold (ν.map x) (by linarith : 0 < L d)
  obtain ⟨φ,hφ,happ⟩ := port_approx ports hp X a ha f hf R x hx hlim ht₀
  have h := happ.band hd hL r hl hlB ht ht' (hφ.eventually hg) (fun k _ => hf (R k) _) he
  rw [integral_map hx.aemeasurable measurable_fst.aestronglyMeasurable] at h
  exact h

end
end Transition.Band
#print axioms Transition.Band.port_approx
#print axioms Transition.Band.port_band
