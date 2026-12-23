import Transition.EmpiricalTreeWitness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace Transition.Empirical
open P8Hardcore SimpleGraph Finset Part Local
noncomputable section
open Classical

variable {n : ℕ} (G : Graph n)

theorem empirical_ball_connected (r : ℕ) (i : Fin n) :
    (G.induce (↑(ball G r i) : Set (Fin n))).Connected := by
  let S := ball G r i
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,close_refl⟩
  change (G.induce (↑S : Set (Fin n))).Connected
  letI : Nonempty (↑S : Set (Fin n)) := ⟨⟨i,hi⟩⟩
  have hroot (j : S) :
      (G.induce (↑S : Set (Fin n))).Reachable j (⟨i,hi⟩ : S) := by
    have hj : Close G r i j.val := (mem_filter.mp j.property).2
    obtain ⟨p,hp⟩ := hj.symm
    have hsub : {x | x ∈ p.support} ⊆ (↑S : Set (Fin n)) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (show Close G r x i from
        ⟨p.dropUntil x hx, (p.length_dropUntil_le hx).trans hp⟩).symm⟩
    have hc := p.connected_induce_support
    have he := hc (⟨j.val, p.start_mem_support⟩ : {x | x ∈ p.support})
      ⟨i,p.end_mem_support⟩
    exact he.map (G.induceHomOfLE hsub).toHom
  exact Connected.mk (fun j k => (hroot j).trans (hroot k).symm)

theorem inducedEdges_card_induce (S : Finset (Fin n)) :
    (inducedEdges G S).card = Nat.card (G.induce (↑S : Set (Fin n))).edgeSet := by
  let J := G.induce (↑S : Set (Fin n))
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  change (inducedEdges G S).card = J.edgeFinset.card
  let e := (Function.Embedding.subtype (fun x : Fin n => x ∈ S)).sym2Map
  have he : J.edgeFinset.map e = inducedEdges G S := by
    ext z
    induction z using Sym2.ind with
    | h a b =>
      constructor
      · intro hz
        obtain ⟨w,hw,hwe⟩ := mem_map.mp hz
        induction w using Sym2.ind with
        | h x y =>
          have hxy : G.Adj x.val y.val := J.mem_edgeSet.mp (mem_edgeFinset.mp hw)
          change Sym2.mk (x.val, y.val) = Sym2.mk (a,b) at hwe
          rw [← hwe]
          exact (mem_inducedEdges G).mpr ⟨hxy,x.property,y.property⟩
      · intro hm
        obtain ⟨hab,ha,hb⟩ := (mem_inducedEdges G).mp hm
        exact mem_map.mpr ⟨Sym2.mk (⟨a,ha⟩,⟨b,hb⟩),
          mem_edgeFinset.mpr (J.mem_edgeSet.mpr hab),rfl⟩
  rw [← he,card_map]

theorem cyclic_ball_dense (r : ℕ) (i : Fin n)
    (h : ¬ (G.induce (↑(ball G r i) : Set (Fin n))).IsAcyclic) :
    (ball G r i).card ≤ (inducedEdges G (ball G r i)).card := by
  let S := ball G r i
  let J := G.induce (↑S : Set (Fin n))
  have hc : J.Connected := empirical_ball_connected G r i
  have he := hc.card_vert_le_card_edgeSet_add_one
  have hne : Nat.card J.edgeSet + 1 ≠ Nat.card (↑S : Set (Fin n)) := fun hcard =>
    h ((isTree_iff_connected_and_card.mpr ⟨hc,hcard⟩).2)
  have hcard : Nat.card (↑S : Set (Fin n)) = S.card := by
    rw [Set.Nat.card_coe_set_eq,Set.ncard_coe_Finset]
  rw [← inducedEdges_card_induce G S] at he hne
  rw [hcard] at he hne
  change S.card ≤ (inducedEdges G S).card
  omega

def denseSupports (M : ℕ) :=
  univ.filter fun S : Finset (Fin n) => S.card ≤ M ∧ S.card ≤ (inducedEdges G S).card

theorem cyclic_ball_count {d : ℕ} (hd : DegreeLE G d) (r : ℕ) :
    (univ.filter (fun i : Fin n =>
      ¬ (G.induce (↑(ball G r i) : Set (Fin n))).IsAcyclic)).card ≤
      (d+1)^r * (denseSupports G ((d+1)^r)).card := by
  let T := denseSupports G ((d+1)^r)
  have hset : univ.filter (fun i : Fin n =>
      ¬ (G.induce (↑(ball G r i) : Set (Fin n))).IsAcyclic) ⊆ T.biUnion id := by
    intro i hi
    exact mem_biUnion.mpr ⟨ball G r i,
      mem_filter.mpr ⟨mem_univ _,Spread.ball_card G hd i r,
        cyclic_ball_dense G r i (mem_filter.mp hi).2⟩,mem_filter.mpr ⟨mem_univ _,close_refl⟩⟩
  refine (card_le_card hset).trans (card_biUnion_le.trans ?_)
  have he := sum_le_sum (s := T) (fun S hS => (mem_filter.mp hS).2.1)
  simpa only [id_eq,sum_const,smul_eq_mul,mul_comm] using he

end
end Transition.Empirical

#print axioms Transition.Empirical.cyclic_ball_count
