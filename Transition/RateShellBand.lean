import Transition.RateShell
import Transition.RateAligned
import Transition.RatePortBand

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory Empirical
open scoped Topology
variable {d : ℕ} {τ l B : ℝ} {n : ℕ → ℕ} {G : ∀ k, Graph (n k)}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {spin : Option (Fin d) → Ω → ℝ} {m : Option (Fin d) → ℕ → MeasurableSpace Ω}
  {u : ℕ → Ω → Star d}

theorem Shell.occupancy (h : Shell ν spin m u) {x : Ω → Star d} {φ : ℕ → ℕ}
    (ht : ∀ᵐ ω ∂ν, Tendsto (fun k => u (φ k) ω) atTop (𝓝 (x ω))) :
    (∫ ω, (x ω).1 ∂ν) = ∫ ω, spin none ω ∂ν := by
  have hm (k : ℕ) : Measurable (fun ω => (u (φ k) ω).1) :=
    (h.adapted none (φ k)).mono (h.sub none (φ k)) le_rfl
  have he (k : ℕ) : (∫ ω, (u (φ k) ω).1 ∂ν) = ∫ ω, spin none ω ∂ν := by
    simpa only [coord,mul_one] using h.conditional none (φ k) (fun _ => 1)
      measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hh : Tendsto (fun k => ∫ ω, (u (φ k) ω).1 ∂ν)
      atTop (𝓝 (∫ ω, (x ω).1 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (hm k).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro k
      apply Eventually.of_forall
      intro ω
      have hh : 0 ≤ (u (φ k) ω).1 ∧ (u (φ k) ω).1 ≤ 1 := h.bounded _ _ none
      rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
      exact hh.2
    · exact ht.mono (fun _ h₀ => h₀.fst_nhds)
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr fun k => (he k).symm)

theorem shell_band (hd : 0 < d) (hL : 100 ≤ L d)
    (r : RateHighReady d B) (hl : 1 ≤ l) (hlB : l ≤ B)
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ports : ∀ k, Fin (n k) → Fin d → Fin (n k)) (hp : ∀ k, Ports (G k) (ports k))
    (X : ∀ k, State (G k)) (a : ∀ r, Ω → PortPattern d r)
    (ha : PortLimit G ports X ν a)
    (f : ∀ r, PortPattern d r → ℝ) (hf : ∀ r i, 0 ≤ f r i ∧ f r i ≤ 1)
    (R : ℕ → ℕ) (h : Shell ν spin m u)
    (hlocal : ∀ k, ∀ᵐ ω ∂ν, u (2*k) ω = factorStar (f (R k)) (a (R k+1) ω))
    (halign : ∀ k, ∀ᵐ ω ∂ν, Aligned l (u (2*k+1) ω)) :
    L d-22*log (L d) ≤ d*(∫ ω, spin none ω ∂ν) ∧
      d*(∫ ω, spin none ω ∂ν) ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  obtain ⟨x,φ,hx,_,hsub⟩ := h.subsequence
  have hh := h.occupancy (φ:=fun k => 2*φ k) (x:=x) (hsub.mono fun _ h₀ => h₀.1)
  rw [← hh]
  apply port_band hd hL r hl hlB hg ports hp X a ha f hf (R ∘ φ) x hx
  · filter_upwards [hsub,ae_all_iff.mpr hlocal] with ω hw hd'
    exact hw.1.congr fun k => hd' (φ k)
  · exact limit_equation (by linarith) hx (u:=fun k => u (2*φ k+1))
      (fun k => halign (φ k)) (hsub.mono fun _ h₀ => h₀.2)

end
end Transition.Band
#print axioms Transition.Band.shell_band
