import Transition.EmpiricalTiltBand
import Transition.EmpiricalBandEvent
import Transition.EmpiricalAddressCover

namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local Real
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4200000

def OccupationBandEvent (d : ℕ) (B D ε : ℝ) (n : ℕ) (G : Graph n) : Prop :=
  ∀ z : ℝ, 1 ≤ z → z ≤ B → ∀ u : State G → ℝ, normSq (law G z) u = 1 →
    birthEnergy G (fun _ => z) u ≤ D →
    let μ (X : State G) := law G z X * (u X)^2
    let f (X : State G) := (d:ℝ)*(X.val.card/(n:ℝ))
    L d-22*log (L d)-ε < mean μ f ∧
      mean μ f < 2*(z/(1+z))*L d+28*log (L d)+ε

theorem occupation_band_whp {d : ℕ} (hd : 0 < d) (hL : 100 ≤ L d)
    {B D ε : ℝ} (ready : RateHighReady d B) (hD : 0 ≤ D) (hε : 0 < ε)
    (hEvent : WithHighProbabilityDegree d (Event d)) :
    WithHighProbabilityDegree d (OccupationBandEvent d B D ε) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply whp_of_locally_tree_sequences hd hEvent
  intro n G hn hlarge hreg hg hbad
  apply Classical.byContradiction
  intro hfail
  have hfail' (k : ℕ) : ∃ i ≥ k, ¬ OccupationBandEvent (q+1) B D ε (n i) (G i) := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact hfail (eventually_atTop.mpr ⟨k,h⟩)
  choose φ hφ hf using hfail'
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hw (k : ℕ) : ∃ z : ℝ, 1 ≤ z ∧ z ≤ B ∧
      ∃ u : State (G (φ k)) → ℝ, normSq (law (G (φ k)) z) u = 1 ∧
        birthEnergy (G (φ k)) (fun _ => z) u ≤ D ∧
        ¬(L (q+1)-22*log (L (q+1))-ε <
            mean (fun X => law (G (φ k)) z X*(u X)^2)
              (fun X => ((q+1:ℕ):ℝ)*(X.val.card/(n (φ k):ℝ))) ∧
          mean (fun X => law (G (φ k)) z X*(u X)^2)
              (fun X => ((q+1:ℕ):ℝ)*(X.val.card/(n (φ k):ℝ))) <
            2*(z/(1+z))*L (q+1)+28*log (L (q+1))+ε) := by
    have h := hf k
    simp only [OccupationBandEvent,not_forall] at h
    obtain ⟨z,hz₁,hz₂,u,hu,he,hbad⟩ := h
    exact ⟨z,hz₁,hz₂,u,hu,he,hbad⟩
  choose z hzl hzu u hu he hfalse using hw
  choose ports hp using fun k => regular_tree_ports (G := G (φ k)) hd (hreg (φ k))
  choose a ha using fun k => show ∃ a : Forward (ports k), True from
    let ⟨a⟩ := (hp k).forward
    ⟨a,trivial⟩
  let N := Address.neighbor (q := q)
  have hN : TreePorts (Address.tree q) N :=
    ⟨Address.neighbor_adj,Address.neighbor_injective, Address.neighbor_onto⟩
  have hb := tilted_occupation_band (o := Address.root) (fun k => hn (φ k))
    (hlarge.comp ht) (fun k => G (φ k)) (fun k v => (hreg (φ k) v).le)
    (Address.isTree q) hN (fun k => Address.project (a k))
    (fun k => Address.project_cover (hp k) (a k)) (fun _ _ => rfl)
    (fun r => (hbad r).comp ht)
    (fun k X => Address.randomCover (hp k) (a k) (hn (φ k)) (fun j => decide (j ∈ X.val)))
    (fun _ _ _ => rfl) hd hL ready (ht.eventually hg) (fun k => ⟨hzl k,hzu k⟩) u hu hD he hε
  obtain ⟨k,hk⟩ := hb.exists
  exact hfalse k hk

end
end Transition.Empirical

#print axioms Transition.Empirical.occupation_band_whp
