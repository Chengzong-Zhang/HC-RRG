import Transition.SmallActivityBridgeMarginal
import Transition.SmallActivityBridgeViolation
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}
variable {T : SimpleGraph V}

theorem DrawLimit.markov [Countable V] [Infinite V] [IsProbabilityMeasure ν]
    (h : DrawLimit G v g R p π id ν)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hd : ∀ i, DegreeLE (G i) d) (hT : T.IsTree)
    (hN : TreePorts T N) (hu : ∀ i, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hv : ∀ i, 0 < v i) (hl : Tendsto v atTop (𝓝 l))
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => v i) (R i) / (n i:ℝ)) atTop (𝓝 0))
    {κ s b : ℝ} {A : ∀ m, Graph m → Prop}
    (hr : Rigid61 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)
    (hs : Scale d s) (hb : Turn d s b)
    (hlo : 1/(2*(d:ℝ)) ≤ l) (hhi : l ≤ Real.exp (b-(d:ℝ)^(-κ))) :
    TreeGibbs T (ν.map spins) l ∧ TreeMarkovLaw T d (ν.map spins) l := by
  choose q hq using fun i j => (hu i).fiber (hn i) j
  have hR' := hR
  have he' := he
  simp_rw [Small.stateFintype_eq] at hR' he'
  obtain ⟨μ,hμ,hgibbs,hm,hfix⟩ := fixed_markov (G:=G) (v:=v) (R:=R) (o:=o)
    hn hn' hd hT hN (fun i j => π i (q i j)) (fun i j => hπ i _)
    (fun i j => (mem_filter.mp (hq i j)).2) hbad hv hl hR' he' hr hg ht hs hb hlo hhi
  letI := hμ
  rw [h.spins_eq hn hu hp hπ hfix]
  exact ⟨hgibbs,hm⟩
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.markov