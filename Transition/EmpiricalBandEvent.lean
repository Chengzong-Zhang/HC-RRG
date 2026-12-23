import Transition.EmpiricalCoverEnergy
import Transition.EmpiricalTreeEvent
import Transition.RelaxedFineMesh
import Transition.RateHighLimit

namespace Transition.Empirical
open Classical P8Hardcore Finset SimpleGraph Part Local Band Filter Relaxed
open scoped Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem badRootFraction_mono (G : Graph n) {r R : ℕ} (hr : r ≤ R) :
    badRootFraction G r ≤ badRootFraction G R := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  have hsub : (↑(ball G r i) : Set (Fin n)) ⊆ ↑(ball G R i) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.mono hr⟩
  refine mem_filter.mpr ⟨mem_univ _,fun hg => (mem_filter.mp hi).2 ?_⟩
  intro x p hc
  let e := G.induceHomOfLE hsub
  exact hg (p.map e.toHom) (hc.map e.injective)

theorem badRootFraction_whp (d r : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    WithHighProbabilityDegree d (fun n G => badRootFraction G r ≤ ε) := by
  intro η hη
  obtain ⟨N,hN⟩ := locally_tree_whp d r hd ε hε η hη
  refine ⟨N,fun n hn he hdn => (hN n hn he hdn).trans (prob_mono ?_)⟩
  exact fun G h => (div_le_iff₀ (Nat.cast_pos.mpr (hd.trans hdn))).mpr h

/-- A deterministic assertion verified on all asymptotically tree-like
sequences in the graph event holds with high probability. -/
theorem whp_of_locally_tree_sequences {d : ℕ} (hd : 0 < d) (hEvent : WithHighProbabilityDegree d (Event d))
    (P : ∀ n, Graph n → Prop)
    (hP : ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)), (∀ k, 0 < n k) → Tendsto n atTop atTop →
      (∀ k j, ((G k).neighborSet j).ncard = d) → (∀ᶠ k in atTop, Event d (n k) (G k)) →
      (∀ r, Tendsto (fun k => badRootFraction (G k) r) atTop (𝓝 0)) →
      ∀ᶠ k in atTop, P (n k) (G k)) :
    WithHighProbabilityDegree d P := by
  let ε (r : ℕ) := 1/((r:ℝ)+1)
  have hε (r : ℕ) : 0 < ε r := by unfold ε; positivity
  have hex : ∃ r, ∀ n ≥ r, d < n → ∀ G : RegularGraph d n,
      Event d n G.val → badRootFraction G.val r ≤ ε r → P n G.val := by
    by_contra! hh
    choose n hnr hnd G hg hbad hfail using hh
    have ht : Tendsto n atTop atTop := tendsto_atTop_mono hnr tendsto_id
    have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have htree (r : ℕ) : Tendsto (fun k => badRootFraction (G k).val r) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
        (Eventually.of_forall fun k => by unfold badRootFraction; positivity) ?_
      filter_upwards [eventually_ge_atTop r] with k hk
      exact (badRootFraction_mono (G k).val hk).trans (hbad k)
    obtain ⟨k,hk⟩ := (hP n (fun k => (G k).val) (fun k => hd.trans (hnd k)) ht
      (fun k => (G k).property) (Eventually.of_forall hg) htree).exists
    exact hfail k hk
  obtain ⟨r,hr⟩ := hex
  intro η hη
  obtain ⟨N,hN⟩ := whp_and hEvent (badRootFraction_whp d r hd (hε r)) η hη
  refine ⟨max N r,fun n hn he hd' => (hN n ((le_max_left _ _).trans hn) he hd').trans ?_⟩
  unfold uniformProb
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro H hH
  apply mem_filter.mpr
  let A (J : RegularGraph d n) := Event d n J.val ∧ badRootFraction J.val r ≤ ε r
  letI : DecidablePred A := fun J => Classical.propDecidable (A J)
  change H ∈ @filter _ A (fun J => Classical.propDecidable (A J)) univ at hH
  have hA := (@mem_filter _ A (fun J => Classical.propDecidable (A J)) univ H).mp hH
  obtain ⟨hg',hb'⟩ := hA.2
  exact ⟨mem_univ _,hr n ((le_max_right _ _).trans hn) hd' H hg' hb'⟩

end
end Transition.Empirical

#print axioms Transition.Empirical.whp_of_locally_tree_sequences
