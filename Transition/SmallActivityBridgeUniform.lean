import Transition.EmpiricalSparseSupport
import Transition.EmpiricalBandEvent
import Transition.SmallActivityMarkAsymptotic

namespace Transition.Empirical
open Classical P8Hardcore Filter Small Amp Relaxed
open scoped Topology
noncomputable section

/-- Any fixed finite initial segment of high-probability tests holds on
one graph event. The error in the graph limit is taken after fixing the segment. -/
private theorem prefix_for_uniform {d : ℕ} (E : ℕ → ∀ n, Graph n → Prop)
    (hE : ∀ k, WithHighProbabilityDegree d (E k)) (k : ℕ) :
    WithHighProbabilityDegree d (fun n G => ∀ j ≤ k, E j n G) := by
  induction k with
  | zero =>
    intro ε hε
    obtain ⟨M,hM⟩ := hE 0 ε hε
    exact ⟨M,fun n hn he hd => (hM n hn he hd).trans (prob_mono fun _ h j hj =>
      (Nat.eq_zero_of_le_zero hj).symm ▸ h)⟩
  | succ k ih =>
    intro ε hε
    obtain ⟨M,hM⟩ := whp_and ih (hE (k+1)) ε hε
    refine ⟨M,fun n hn he hd => (hM n hn he hd).trans (prob_mono fun _ h j hj => ?_)⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact h.2
    · exact h.1 j (Nat.le_of_lt_succ hj)

private theorem regular_prob_mono {d n : ℕ} {A B : Graph n → Prop}
    (h : ∀ H : RegularGraph d n, A H.val → B H.val) :
    uniformProb d n A ≤ uniformProb d n B := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro H hH
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h H (Finset.mem_filter.mp hH).2⟩

/-- The index in P may vary along a bad sequence. A diagonal witness
for each admissible graph sequence suffices to choose one common index
before sampling the graph. No monotonicity in the index is required. -/
theorem uniform_whp_of_sparse_tree_sequences {d : ℕ} (hd : 0 < d)
    {E : ∀ n, Graph n → Prop} {P : ℕ → ∀ n, Graph n → Prop} (hE : WithHighProbabilityDegree d E)
    (hP : ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)),
      (∀ k, 0 < n k) → Tendsto n atTop atTop →
      (∀ k v, ((G k).neighborSet v).ncard = d) →
      (∀ᶠ k in atTop, E (n k) (G k)) → RandomMark.Hosts n G →
      (∀ R, Tendsto (fun k => badRootFraction (G k) R) atTop (𝓝 0)) →
      ∃ k, P k (n k) (G k)) :
    ∃ k, WithHighProbabilityDegree d (P k) := by
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  choose ρ hρ hSparse using fun k => sparse_whp d hd (hε k)
  let Test (k n : ℕ) (G : Graph n) :=
    ((∀ v, (G.neighborSet v).ncard = d) → Native81.spatial G k) ∧
    Native81.sparse G (ε k) (ρ k*n) ∧ badRootFraction G k ≤ ε k
  have hTest (k : ℕ) : WithHighProbabilityDegree d (Test k) :=
    whp_and (spatial_whp d k hd) (whp_and (hSparse k) (badRootFraction_whp d k hd (hε k)))
  have hPrefix (k : ℕ) := prefix_for_uniform Test hTest k
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∃ k, ∀ n ≥ k, d < n → ∀ G : RegularGraph d n,
      E n G.val → (∀ j ≤ k, Test j n G.val) → P k n G.val := by
    by_contra! hh
    choose n hnk hnd G he ht hf using hh
    have hn : Tendsto n atTop atTop := tendsto_atTop_mono hnk tendsto_id
    have hHosts : RandomMark.Hosts n (fun k => (G k).val) := by
      intro R η hη
      obtain ⟨r,hr⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
      refine ⟨ρ r,hρ r,?_⟩
      filter_upwards [eventually_ge_atTop R,eventually_ge_atTop r] with k hk hk'
      refine ⟨((ht k R hk).1 (G k).property),?_⟩
      have hs := Native81.edge_of _ (ht k r hk').2.1
      intro S hS
      exact (hs S hS).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have htree (R : ℕ) : Tendsto (fun k => badRootFraction (G k).val R) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun k => by unfold badRootFraction; positivity) ?_
      filter_upwards [eventually_ge_atTop R] with k hk
      exact (badRootFraction_mono (G k).val hk).trans (ht k k le_rfl).2.2
    obtain ⟨k,hk⟩ := (hP n (fun k => (G k).val) (fun k => hd.trans (hnd k)) hn
      (fun k => (G k).property) (Eventually.of_forall he) hHosts htree)
    exact hf k hk
  obtain ⟨k,hk⟩ := hex
  refine ⟨k,?_⟩
  intro ε' hε'
  obtain ⟨M,hM⟩ := whp_and hE (hPrefix k) ε' hε'
  refine ⟨max M k,fun n hn he hd' => (hM n ((le_max_left _ _).trans hn) he hd').trans ?_⟩
  exact regular_prob_mono fun G h => hk n ((le_max_right _ _).trans hn) hd' G h.1 h.2

end
end Transition.Empirical

#print axioms Transition.Empirical.uniform_whp_of_sparse_tree_sequences