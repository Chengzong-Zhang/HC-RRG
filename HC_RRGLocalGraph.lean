import Transition.SmallActivitySemantic91
import Transition.SmallActivityMarks
import Transition.SmallActivityPinEstimate

namespace HC_RRG
open Classical Finset Real P8Hardcore Transition Transition.Local
noncomputable section
set_option maxHeartbeats 900000

/-- The remaining sites after fixing the exterior of `B` to the feasible
configuration `X` and removing sites forced vacant by an occupied exterior site. -/
def unforcedSites {V : Type} (G : SimpleGraph V) (B : Finset V) (X : State G) : Finset V :=
  B.filter (fun i => ∀ j ∈ X.val \ B, ¬ G.Adj i j)

theorem unforcedSites_eq {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G) :
    unforcedSites G B X = freeSet G B X := by
  have hmem (j : Fin n) : j ∈ (fixedPart G B X).val ↔ j ∈ X.val ∧ j ∉ B := by
    simp [fixedPart]
  ext i
  simp only [unforcedSites,freeSet,mem_filter,mem_sdiff]
  constructor
  · intro ⟨hi,h⟩
    refine ⟨hi,(available_iff_neighbors G (fixedPart G B X) i).mpr ⟨?_,?_⟩⟩
    · exact fun hj => ((hmem i).mp hj).2 hi
    · exact fun j hj => h j ((hmem j).mp hj)
  intro ⟨hi,h⟩
  exact ⟨hi,fun j hj => ((available_iff_neighbors G _ i).mp h).2 j ((hmem j).mpr hj)⟩

/-- Revised E.2. `Native91.bounds` is the explicit Gibbs-weighted entropy and
energy pair on legal sites. Deleting fixed and forced sites keeps the same constants. -/
def LocalGraphBounds : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DegreeLE G d → SingleCycle G →
        ∀ u : V → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) → Native91.bounds G u C γ ∧
          ∀ (B : Finset V) (X : State G),
            Native91.bounds (G.comap (fun i : ↥(unforcedSites G B X) => i.val))
              (fun i => u i.val) C γ

theorem localGraphBounds : LocalGraphBounds := by
  intro d hd a ha ha'
  obtain ⟨C,γ,hC,hγ,h⟩ := lemma91_proved d hd a ha ha'
  refine ⟨C,γ,hC,hγ,?_⟩
  intro V inst G hdeg hcycle u hu
  obtain ⟨hbase,hpin⟩ := h V G hdeg hcycle u hu
  refine ⟨Native91.bounds_of_local G u hbase,?_⟩
  intro B X
  exact Native91.bounds_of_local _ _
    (hpin ↥(unforcedSites G B X) Subtype.val Subtype.val_injective)

section Partition

variable {n : ℕ} (G : Graph n)

private abbrev induced (S : Finset (Fin n)) := G.comap (fun i : ↥S => i.val)

private def connectedBlock (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if hi : i ∈ S then S.filter (fun j => ∃ hj : j ∈ S,
    (induced G S).Reachable ⟨i,hi⟩ ⟨j,hj⟩) else ∅

private theorem mem_connectedBlock {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) :
    j ∈ connectedBlock G S i ↔ ∃ hj : j ∈ S, (induced G S).Reachable ⟨i,hi⟩ ⟨j,hj⟩ := by
  rw [connectedBlock,dif_pos hi,mem_filter]
  constructor
  · exact And.right
  rintro ⟨hj,h⟩
  exact ⟨hj,⟨hj,h⟩⟩

private theorem connectedBlock_subset (S : Finset (Fin n)) (i : Fin n) :
    connectedBlock G S i ⊆ S := by
  by_cases hi : i ∈ S
  · exact fun _ hj => ((mem_connectedBlock G hi).mp hj).choose
  · simp [connectedBlock,hi]

private theorem connectedBlock_self {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    i ∈ connectedBlock G S i := (mem_connectedBlock G hi).mpr ⟨hi,.rfl⟩

private theorem connectedBlock_same {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S)
    (hj : j ∈ connectedBlock G S i) : connectedBlock G S j = connectedBlock G S i := by
  obtain ⟨hjS,hij⟩ := (mem_connectedBlock G hi).mp hj
  ext v
  rw [mem_connectedBlock G hjS,mem_connectedBlock G hi]
  constructor
  · rintro ⟨hv,hjv⟩
    exact ⟨hv,hij.trans hjv⟩
  · rintro ⟨hv,hiv⟩
    exact ⟨hv,hij.symm.trans hiv⟩

private theorem connectedBlock_walk {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S)
    (hj : j ∈ connectedBlock G S i) :
    ∃ p : G.Walk i j, p.length ≤ S.card ∧ ∀ k ∈ p.support, k ∈ connectedBlock G S i := by
  obtain ⟨hjS,hij⟩ := (mem_connectedBlock G hi).mp hj
  obtain ⟨p,hp⟩ := hij.exists_isPath
  let incl : induced G S →g G := SimpleGraph.Hom.comap (fun x : ↥S => x.val) G
  refine ⟨p.map incl,?_⟩
  constructor
  · rw [SimpleGraph.Walk.length_map]
    simpa using hp.length_lt.le
  intro k hk
  rw [SimpleGraph.Walk.support_map] at hk
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hk
  change v.val = k at he
  subst k
  exact (mem_connectedBlock G hi).mpr ⟨v.property,(p.takeUntil v hv).reachable⟩

/-- Revised E.3, with an internal walk of bounded length in each block.
The seed law is uniform on a finite space fixed for the host graph. -/
def LocalSparsePartition : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ ζ : ℝ, 0 < ζ → ∃ η : ℝ, ∃ r : ℕ, 0 < η ∧
    ∀ n (G : Graph n), DegreeLE G d →
      ∃ (Seed : Type) (_ : Fintype Seed) (_ : Nonempty Seed)
        (B : Seed → Finset (Fin n) → Fin n → Finset (Fin n)),
        (∀ e W i, (i ∉ W → B e W i = ∅) ∧ (i ∈ W → i ∈ B e W i) ∧
          ∀ j ∈ B e W i, j ∈ W ∧ B e W j = B e W i ∧
            ∃ p : G.Walk i j, p.length ≤ r ∧ ∀ k ∈ p.support, k ∈ B e W i) ∧
        (∀ e W Z i, (∀ j (p : G.Walk i j), p.length ≤ r → (j ∈ W ↔ j ∈ Z)) →
          (i ∈ W ↔ i ∈ Z) ∧ B e W i = B e Z i) ∧
        ∀ W, (∀ U ⊆ W, ((Part.edges G U fun _ _ => True).card:ℝ) ≤ (1+η)*U.card) →
          (∑ e : Seed, ((Part.edges G W (fun i j => B e W i ≠ B e W j)).card:ℝ)) /
            Fintype.card Seed ≤ ζ*W.card

theorem localSparsePartition : LocalSparsePartition := by
  intro d hd ζ hζ
  obtain ⟨η,r,hη,h⟩ := lemma101_semantic_proved d hd ζ hζ
  refine ⟨η,r+(d+1)^r,hη,?_⟩
  intro n G hdeg
  have hcard (i : Fin n) : (univ.filter (G.Adj i)).card ≤ d := by
    have he : ((univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by ext; simp
    rw [← Set.ncard_coe_Finset,he]
    exact hdeg i
  obtain ⟨Seed,inst,hne,B,hblocks,hlocal,hbound⟩ := h n G hcard
  let B' (e : Seed) (W : Finset (Fin n)) (i : Fin n) := connectedBlock G (B e W i) i
  refine ⟨Seed,inst,hne,B',?_,?_,?_⟩
  · intro e W i
    refine ⟨fun hi => by simp [B', (hblocks e W i).1 hi,connectedBlock],
      fun hi => connectedBlock_self G ((hblocks e W i).2.1 hi),?_⟩
    intro j hj
    have hiW : i ∈ W := by
      by_contra hn
      simp [B', (hblocks e W i).1 hn,connectedBlock] at hj
    have hi := (hblocks e W i).2.1 hiW
    have hj' := connectedBlock_subset G (B e W i) i hj
    obtain ⟨hjW,he,_⟩ := (hblocks e W i).2.2 j hj'
    obtain ⟨p,hp,hs⟩ := connectedBlock_walk G hi hj
    have hsub : B e W i ⊆ Part.ball G r i := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _,((hblocks e W i).2.2 k hk).2.2⟩
    have hb := (card_le_card hsub).trans (Spread.ball_card G hdeg i r)
    refine ⟨hjW,?_,p,(hp.trans hb).trans (Nat.le_add_left _ _),hs⟩
    unfold B'
    rw [he]
    exact connectedBlock_same G hi hj
  · intro e W Z i hl
    have he := hlocal e W Z i (fun j p hp => hl j p (hp.trans (Nat.le_add_right _ _)))
    exact ⟨he.1,congrArg (fun S => connectedBlock G S i) he.2⟩
  · intro W hW
    have hedge (e : Seed) :
        Part.edges G W (fun i j => B' e W i ≠ B' e W j) =
          Part.edges G W (fun i j => B e W i ≠ B e W j) := by
      ext x
      simp only [Part.edges,mem_filter,mem_product]
      constructor
      · rintro ⟨hx,ha,hl,hdiff⟩
        refine ⟨hx,ha,hl,fun he => hdiff ?_⟩
        have hi := (hblocks e W x.1).2.1 hx.1
        have hj : x.2 ∈ B e W x.1 := he.symm ▸ (hblocks e W x.2).2.1 hx.2
        have hadj : (induced G (B e W x.1)).Adj ⟨x.1,hi⟩ ⟨x.2,hj⟩ := by
          change G.Adj x.1 x.2
          exact ha
        have hreach : x.2 ∈ B' e W x.1 :=
          (mem_connectedBlock G hi).mpr ⟨hj,⟨.cons hadj .nil⟩⟩
        unfold B'
        rw [← he]
        exact (connectedBlock_same G hi hreach).symm
      · rintro ⟨hx,ha,hl,hdiff⟩
        refine ⟨hx,ha,hl,fun he => hdiff ?_⟩
        have hj : x.2 ∈ B' e W x.1 :=
          he.symm ▸ connectedBlock_self G ((hblocks e W x.2).2.1 hx.2)
        exact ((hblocks e W x.1).2.2 x.2 (connectedBlock_subset G (B e W x.1) x.1 hj)).2.1.symm
    simpa only [hedge] using hbound W hW

end Partition
end
end HC_RRG

#print axioms HC_RRG.localGraphBounds
#print axioms HC_RRG.localSparsePartition
