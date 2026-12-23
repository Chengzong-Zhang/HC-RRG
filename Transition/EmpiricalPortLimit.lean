import Transition.EmpiricalPortKernel
import Transition.EmpiricalDrift

namespace Transition.Empirical
open P8Hardcore Finset Filter
open scoped Topology
noncomputable section
open Classical
attribute [local instance high] Small.stateFintype

variable {n d : ℕ} (G : Graph n) (ports : Fin n → Fin d → Fin n)

theorem empiricalPattern_residual {z : ℝ} (hz : 0 < z) (X : State G) (r : ℕ)
    (hports : ∀ i j, G.Adj i j → ∃ p, ports i p = j)
    (ψ : PortPattern d (r+1) → ℝ) :
    mean (empiricalPattern G ports X (r+1)) (fun a => ψ a-rootUpdate z ψ a) =
      averageResidual (siteKernel G (fun _ => z))
        (fun i Y => ψ (portPattern G ports (r+1) Y i)) X := by
  rw [empiricalPattern_mean]
  simp only [averageResidual, residual, Fintype.card_fin, port_rootUpdate_real G ports hz r X _
    (hports _) ψ]

theorem rootUpdate_continuousAt {z : ℝ} (hz : 0 < z) {r : ℕ}
    (ψ : PortPattern d r → ℝ) (a : PortPattern d r) :
    ContinuousAt (fun z => rootUpdate z ψ a) z := by
  have h : ContinuousAt (fun z : ℝ => z/(1+z)) z :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by positivity)
  exact ((continuousAt_const.sub h).mul continuousAt_const).add (h.mul continuousAt_const)

/-- Local Gibbs residuals commute with the empirical limit for the actual
root update of a hard-core configuration. -/
theorem empirical_root_invariant {n : ℕ → ℕ} (G : ∀ i, Graph (n i))
    (ports : ∀ i, Fin (n i) → Fin d → Fin (n i)) (X : ∀ i, State (G i))
    (hports : ∀ i j k, (G i).Adj j k → ∃ p, ports i j p = k)
    {z : ℕ → ℝ} {z₀ : ℝ} (hz : ∀ i, 0 < z i) (hz₀ : 0 < z₀)
    (h𝓏 : Tendsto z atTop (𝓝 z₀)) {r : ℕ} {q : PortPattern d (r+1) → ℝ}
    (hq : Tendsto (fun i => empiricalPattern (G i) (ports i) (X i) (r+1)) atTop (𝓝 q))
    (ψ : PortPattern d (r+1) → ℝ)
    (hres : Tendsto (fun i => averageResidual (siteKernel (G i) (fun _ => z i))
      (fun j Y => ψ (portPattern (G i) (ports i) (r+1) Y j)) (X i)) atTop (𝓝 0)) :
    mean q ψ = mean q (rootUpdate z₀ ψ) := by
  have hterm (a : PortPattern d (r+1)) :
      Tendsto (fun i => empiricalPattern (G i) (ports i) (X i) (r+1) a *
        (ψ a-rootUpdate (z i) ψ a)) atTop (𝓝 (q a*(ψ a-rootUpdate z₀ ψ a))) :=
    ((continuous_apply a).continuousAt.tendsto.comp hq).mul
      (tendsto_const_nhds.sub ((rootUpdate_continuousAt hz₀ ψ a).tendsto.comp h𝓏))
  have hsum := tendsto_finset_sum (univ : Finset (PortPattern d (r+1))) (fun a _ => hterm a)
  have hsum' : Tendsto (fun i => mean (empiricalPattern (G i) (ports i) (X i) (r+1))
      (fun a => ψ a-rootUpdate (z i) ψ a)) atTop (𝓝 (mean q (fun a => ψ a-rootUpdate z₀ ψ a))) := hsum
  have h0 := tendsto_nhds_unique hsum' (hres.congr fun i =>
    (empiricalPattern_residual (G i) (ports i) (hz i) (X i) r (hports i) ψ).symm)
  unfold mean at h0 ⊢
  simp only [mul_sub, sum_sub_distrib] at h0
  exact sub_eq_zero.mp h0

end
end Transition.Empirical

#print axioms Transition.Empirical.empirical_root_invariant
