import Transition.SmallActivityBridgeUniform
import Transition.SmallActivityBridgeGapFull
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}

open Empirical

def RegularCompact (d : ℕ) (A : Family) (B : ∀ m, Graph m → Prop) :=
  ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ),
    (∀ i, 0 < n i) → Tendsto n atTop atTop →
    (∀ i j, ((G i).neighborSet j).ncard = d) →
    (∀ᶠ i in atTop, B (n i) (G i)) → RandomMark.Hosts n G →
    (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
    (∀ i, A (n i) (G i) (v i)) → AllCuts n G v

def UniformK (A : Family) (c : ℝ) (m : ℕ) (J : Graph m) :=
  ∀ z, A m J z →
    ∀ g, Legal J g → c*E J (fun _ => z) g ≤ K J (fun _ => z) g

theorem uniform_K_of_compact (hd : 0 < d) (A : Family) {B : ∀ m, Graph m → Prop}
    (hv : ∀ m J z, A m J z → 0 < z ∧ z ≤ 1.05)
    (hB : WithHighProbabilityDegree d B)
    (hc : RegularCompact d A B) :
    ∃ c : ℝ, 0 < c ∧ WithHighProbabilityDegree d (UniformK A c) := by
  let ε (i : ℕ) := 1 / ((i:ℝ)+1)
  have he (i : ℕ) : 0 < ε i := by unfold ε;positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  suffices ∃ k, WithHighProbabilityDegree d (UniformK A (ε k)) from
    this.elim fun k hk => ⟨ε k,he k,hk⟩
  apply uniform_whp_of_sparse_tree_sequences (P:=fun k => UniformK A (ε k)) hd hB
  intro n G hn hn' hreg hb hh hbad
  by_contra h
  have hh' (i : ℕ) : ∃ z, A (n i) (G i) z ∧
      ∃ g, Legal (G i) g ∧ E (G i) (fun _ => z) g = 1 ∧ K (G i) (fun _ => z) g < ε i := by
    have hi : ¬UniformK A (ε i) (n i) (G i) := fun hi => h ⟨i,hi⟩
    unfold UniformK at hi
    push_neg at hi
    obtain ⟨z,hz,g,hg,hk⟩ := hi
    exact ⟨z,hz,unit_witness (G i) (hv _ _ _ hz).1 hg hk⟩
  choose v hA g hg hE hK using hh'
  have hunit : Closing.UnitAngular n G v g := by
    apply unit_of_small_K (d:=d) hn' (Eventually.of_forall fun i =>
      ⟨fun j => (hreg i j).le,hv _ _ _ (hA i)⟩)
    filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with i hi
    exact ⟨hg i,hE i,(hK i).le.trans hi⟩
  obtain ⟨b,hb',hl⟩ := (hc n G v hn hn' hreg hb hh hbad hA).full hunit
  obtain ⟨i,hi,hi'⟩ := (hl.and (ht.eventually (gt_mem_nhds hb'))).exists
  exact not_le_of_gt ((hK i).trans hi') hi

theorem gapfull_whp_of_compact (hd : 0 < d) (A : Family) {B : ∀ m, Graph m → Prop}
    (hv : ∀ m J z, A m J z → 0 < z ∧ z ≤ 1.05)
    (hB : WithHighProbabilityDegree d B)
    (hc : RegularCompact d A B) :
    ∃ c : ℝ, 0 < c ∧ WithHighProbabilityDegree d (fun m J =>
      UniformK A c m J ∧ ∀ z, A m J z → c/((1+1.05)*m) ≤ gap J z) := by
  obtain ⟨c,hc',hu⟩ := uniform_K_of_compact hd A hv hB hc
  refine ⟨c,hc',?_⟩
  intro ε he
  obtain ⟨M,hM⟩ := hu ε he
  refine ⟨M,fun m hm he' hd' => (hM m hm he' hd').trans (prob_mono ?_)⟩
  haveI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (hd.trans hd')
  exact fun J hj => ⟨hj,fun z hz => gap_of_K J (hv _ _ _ hz).1 (hv _ _ _ hz).2
    hc' (hj z hz)⟩
end
end Transition.Bridge

#print axioms Transition.Bridge.gapfull_whp_of_compact