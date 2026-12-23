import Transition.EmpiricalTreeEvent
import Transition.SmallActivitySemantic81

namespace Transition.Empirical
open Classical Finset SimpleGraph P8Hardcore Filter Part Local
open scoped Sym2 Topology
noncomputable section
set_option maxHeartbeats 3000000

private theorem denseWitness {n d : ℕ} {G : Graph n} {p : P8Hardcore.Pairing (HalfEdge n d)}
    (hp : P8Hardcore.Realizes G p) (S : Finset (Fin n)) (k : ℕ)
    (hk : k ≤ (inducedEdges G S).card) :
    P8Hardcore.Pairing.HasDensePairingWitness p S.card k := by
  obtain ⟨e,q,he⟩ := P8Hardcore.Pairing.embeddedPairs_of_inducedEdges hp S k hk
  let v : Fin S.card ↪ Fin n := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let f := S.equivFin.toEmbedding.prodMap (Function.Embedding.refl (Fin d))
  have h (z : S × Fin d) :
      (v.prodMap (Function.Embedding.refl (Fin d))) (f z) = (z.1.val,z.2) :=
    Prod.ext (congrArg Subtype.val (S.equivFin.symm_apply_apply z.1)) rfl
  refine ⟨v,e.trans f,q,fun x => ?_⟩
  change p.val ((v.prodMap (Function.Embedding.refl (Fin d))) (f (e x))) =
    (v.prodMap (Function.Embedding.refl (Fin d))) (f (e (q.val x)))
  rw [h,h]
  exact he x

theorem no_fixed_excess_whp (d M : ℕ) (hd : 0 < d) : WithHighProbabilityDegree d
    (fun n G => ∀ S : Finset (Fin n), S.card ≤ M → (inducedEdges G S).card ≤ S.card) := by
  intro η hη
  obtain ⟨α,hα,hS⟩ := simplicityInput_proved d
  let C (h : ℕ) := ((h:ℝ)*d)^(2*(h+1))*Fintype.card (P8Hardcore.Pairing (Fin (2*(h+1))))*
    (2/(d:ℝ))^(h+1)
  let K := ∑ h ∈ range (M+1), C h
  apply eventually_atTop.mp
  filter_upwards [hS,eventually_ge_atTop (4*(M+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K/(α*η)))] with n hsimple hn hK
  intro heven hdn
  let E (G : Graph n) := ∀ S : Finset (Fin n), S.card ≤ M → (inducedEdges G S).card ≤ S.card
  let bad (h : ℕ) (p : P8Hardcore.Pairing (HalfEdge n d)) := P8Hardcore.Pairing.HasDensePairingWitness p h (h+1)
  refine regularGraph_probability_of_pairing d n E α η hα hη.le
    ((function_simplicity_eq n d) ▸ hsimple heven) ?_
  have hsub := P8Hardcore.Pairing.simpleAndFailureProbability_le_witness E
    (fun p => ∃ h ∈ range (M+1), bad h p) (fun p hp => by
      simp only [E,not_forall,Classical.not_imp,not_le] at hp
      obtain ⟨S,hS,hh⟩ := hp
      exact ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hS),
        denseWitness p.property.choose_spec S _ hh⟩)
  refine hsub.trans ((P8Hardcore.Pairing.uniformPairingProb_union_le (range (M+1)) bad).trans ?_)
  calc
    _ ≤ ∑ h ∈ range (M+1), C h/n := by
      refine sum_le_sum fun h hh => ?_
      have hbound : 4*(h+1) ≤ n*d :=
        (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt (mem_range.mp hh))).trans
          (hn.trans (Nat.le_mul_of_pos_right n hd))
      exact P8Hardcore.Pairing.densePairingWitness_excess_probability hd (hd.trans hdn) heven hbound
    _ = K/n := by rw [sum_div]
    _ ≤ α*η := (div_le_iff₀ (Nat.cast_pos.mpr (hd.trans hdn))).mpr
      (((div_le_iff₀ (mul_pos hα hη)).mp hK).trans_eq (mul_comm _ _))

private theorem connected_one_cycle {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (he : G.edgeFinset.card ≤ Fintype.card V) :
    G.IsAcyclic ∨ ∃ x y, (G.deleteEdges {s(x,y)}).IsAcyclic := by
  obtain ⟨T,hT,hTree⟩ := hc.exists_isTree_le
  have hsub : T.edgeFinset ⊆ G.edgeFinset := fun e he =>
    mem_edgeFinset.mpr (edgeSet_mono hT (mem_edgeFinset.mp he))
  have ht : T.edgeFinset.card + 1 = Fintype.card V := by
    have h := (isTree_iff_connected_and_card.mp hTree).2
    rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at h
  let S := G.edgeFinset \ T.edgeFinset
  have hs : S.card ≤ 1 := by
    rw [show S.card = _ from card_sdiff hsub]
    omega
  have hd : G.edgeFinset \ S = T.edgeFinset := by
    ext e
    simp only [S,mem_sdiff,not_and_or,not_not]
    exact ⟨fun h => h.2.resolve_left (not_not_intro h.1),fun h => ⟨hsub h,Or.inr h⟩⟩
  by_cases h : S.Nonempty
  · have hS : S.card = 1 := le_antisymm hs (card_pos.mpr h)
    obtain ⟨e,her⟩ := card_eq_one.mp hS
    induction e using Sym2.ind with
    | h x y =>
      right
      have hh := G.edgeFinset_deleteEdges ({s(x,y)} : Finset (Sym2 V))
      refine ⟨x,y,?_⟩
      have hG : G.deleteEdges {s(x,y)} = T := by
        apply edgeFinset_inj.mp
        rw [← Finset.coe_singleton, hh, ← her]
        exact hd
      exact hG.symm ▸ hTree.2
  · rw [not_nonempty_iff_eq_empty.mp h,sdiff_empty] at hd
    exact Or.inl ((edgeFinset_inj.mp hd).symm ▸ hTree.2)

theorem spatial_whp (d R : ℕ) (hd : 0 < d) : WithHighProbabilityDegree d
    (fun n G => (∀ i, (G.neighborSet i).ncard = d) → Native81.spatial G R) := by
  intro η hη
  obtain ⟨m,hm⟩ := no_fixed_excess_whp d ((d+1)^R) hd η hη
  refine ⟨m,fun n hn he hdn => (hm n hn he hdn).trans (prob_mono ?_)⟩
  intro G hG hreg i
  let S := ball G R i
  have hcard : S.card ≤ (d+1)^R := Spread.ball_card G (fun i => (hreg i).le) i R
  have he' := hG S hcard
  rw [inducedEdges_card_induce G S,Nat.card_eq_fintype_card,← edgeFinset_card] at he'
  have hV : Fintype.card S = S.card := Fintype.card_coe _
  exact connected_one_cycle _ (empirical_ball_connected G R i) (he'.trans_eq hV.symm)

end
end Transition.Empirical

#print axioms Transition.Empirical.spatial_whp
