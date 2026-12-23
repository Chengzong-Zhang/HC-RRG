import Transition.PaperProof
import Transition.Windows
import HC_RRGFiniteTransport
import Transition.Clock

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 350000

-- Revised discrete heat-bath clock, TV and Rayleigh formula.
def HeatBathSlowAt {n : ℕ} (G : Graph n) (d : ℕ) (bstar K c : ℝ) : Prop :=
  ∀ v : ℝ, K*((d:ℝ)^(-(1/3):ℝ)*(Real.log d)^(-(2/3):ℝ)) ≤ v →
    v ≤ 0.01/Real.log d → ∀ b : ℝ, bstar+v ≤ b →
      let P := heatBath G (Real.exp b)
      let w := literalMass G (Real.exp b)
      let r := c*((n:ℝ)/d)*(Real.sqrt (Real.log d)*v^(1.5:ℝ))
      (∀ t : ℕ, (∀ X : State G, Relaxed.Native51.tv P w t X ≤ 1/4) →
        Real.exp r ≤ (t:ℝ)) ∧ Relaxed.Native51.poincare P w ≤ Real.exp (-r)

-- Local deterministic specialization, with fixed parameters and explicit finite-chain facts.
theorem slow_at {n d : ℕ} (G : Graph n) [Nonempty (Fin n)]
    {bstar K c c' : ℝ} (h : Native13.arbitraryKernel G d bstar K c c')
    (v : ℝ) (hv : K*width d ≤ v) (hu : v ≤ 0.01/L d)
    (b : ℝ) (hb : bstar+v ≤ b)
    (hB : 1 ≤ c'*Real.sqrt (v/L d)*N n d) :
    (∀ t : ℕ, (∀ X : State G, Relaxed.Native51.tv (heatBath G (exp b))
      (literalMass G (exp b)) t X ≤ 1/4) →
      exp (c*N n d*height d v) ≤ (t:ℝ)) ∧
    Relaxed.Native51.poincare (heatBath G (exp b)) (literalMass G (exp b)) ≤
      exp (-(c*N n d*height d v)) := by
  have hz : 0 < exp b := exp_pos b
  trace "hz"
  have hk : IsKernel (heatBath G (exp b)) := fin_heat_kernel G hz
  trace "hk"
  have hr : IsReversible (literalMass G (exp b)) (heatBath G (exp b)) :=
    literal_heat_reversible G hz
  trace "hr"
  have hs : evolve (heatBath G (exp b)) (literalMass G (exp b)) = literalMass G (exp b) :=
    fin_heat_stationary G hz
  trace "hs"
  unfold Native13.arbitraryKernel at h
  trace "unfold"
  have hh := h v hv hu b hb
  trace "hh"
  dsimp only at hh
  trace "dsimp"
  have hloc := heat_jump_bound G hz hB
  trace "hloc"
  have hbound := hh (heatBath G (exp b)) hk.1 hk.2 (congrFun hs) hloc
  trace "hbound"
  exact ⟨hbound.1,hbound.2 hr⟩

theorem slow_specialize {n d : ℕ} (hn : 0 < n) (G : Graph n) {bstar K c c' : ℝ}
    (h : Native13.arbitraryKernel G d bstar K c c')
    (hsize : ∀ v : ℝ, K*width d ≤ v → (1:ℝ) ≤ c'*Real.sqrt (v/L d)*N n d) :
    HeatBathSlowAt G d bstar K c := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold HeatBathSlowAt
  intro v hv hu b hb
  exact slow_at G h v hv hu b hb (hsize v hv)

end
end HC_RRG
#print axioms HC_RRG.slow_at
#print axioms HC_RRG.slow_specialize
