import Transition.RateBandSemantic
import Transition.RateTreeGeometry
import Transition.RateSiteGibbs
import Transition.RateCylinder
import Transition.RateWeak
import Transition.RateTailHigh
import Transition.RateDLRBand

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory
open scoped Topology
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
  {o : V} {n : ℕ} {G : SimpleGraph (Fin n)} {s : Fin n → Bool}
  {ν : Measure (V → Bool)} {l : ℝ}

def GraphCover.toCover (c : GraphCover T o G s) (hN : TreePorts T N) :
    RandomCover N o G s where
  W := c.W
  space := c.m
  law := c.law
  prob := c.probability
  proj := c.image
  cover := by
    filter_upwards [c.localBij] with w hw
    refine ⟨hN.inj,?_,?_,?_⟩
    · intro v j k he
      exact hN.inj v ((hw v).injOn (hN.adj v j) (hN.adj v k) he)
    · exact fun v j => (hw v).mapsTo (hN.adj v j)
    · intro v i hi
      obtain ⟨u,hu,hu'⟩ := (hw v).surjOn hi
      obtain ⟨j,rfl⟩ := hN.complete v u hu
      exact ⟨j,hu'⟩
  measurable := c.measurable
  uniform := c.uniform
  cylinder := c.cylinder

theorem TreePorts.weight (hN : TreePorts T N) (l : ℝ) (S : Finset V) (s : V → Bool)
    (x : ↑S → Bool) : completion T l S s x = legalWeight N l S (plug S s x) := by
  have he (t : V → Bool) :
      (∀ v ∈ S, ∀ u, T.Adj v u → ¬(t v = true ∧ t u = true)) ↔ legal N S t := by
    constructor
    · exact fun h v hv j => h v hv _ (hN.adj v j)
    · intro h v hv u hu
      obtain ⟨j,rfl⟩ := hN.complete v u hu
      exact h v hv j
  unfold completion legalWeight
  simp only [he]
  rfl

theorem TreePorts.gibbs_iff (hN : TreePorts T N) : TreeGibbs T ν l ↔ Gibbs N ν l := by
  unfold TreeGibbs
  simp_rw [hN.weight]
  exact ⟨fun h S => ⟨spec_measurable _ _,h S⟩,fun h S => (h S).2⟩

theorem CylinderSite.tree_gibbs [IsProbabilityMeasure ν] (h : CylinderSite N ν l)
    (hl : 0 ≤ l) (hN : TreePorts T N) (ht : T.IsTree) : TreeGibbs T ν l := by
  obtain ⟨a⟩ := hN.forward
  exact hN.gibbs_iff.mpr ((h.single hl).gibbs (treeShape_of_isAcyclic hN a ht.2) hl)

theorem critical_band_semantic_proved : CriticalBandSemantic := by
  intro B _
  obtain ⟨D,hD⟩ := critical_band_proved B
  refine ⟨D+1,fun d hd => ⟨Event d,(hD d (by omega)).1,?_⟩⟩
  intro V _ T o ht hreg n G hg s c ν hν hlim l hl hlB h
  obtain ⟨N,hN,a,ha⟩ := regular_tree_shape ht (by omega : 0 < d) hreg
  exact (hD d (by omega)).2 V N o a ha n G hg s (fun k => (c k).toCover hN) ν hν
    (fun S => tendsto_pi_nhds.mpr (hlim S)) l hl hlB (hN.gibbs_iff.mp h)

theorem critical_band_weak_proved : CriticalBandWeak :=
  critical_band_semantic_proved.weak

end
end Transition.Band
#print axioms Transition.Band.critical_band_semantic_proved
#print axioms Transition.Band.CylinderSite.tree_gibbs
#print axioms Transition.Band.critical_band_weak_proved
