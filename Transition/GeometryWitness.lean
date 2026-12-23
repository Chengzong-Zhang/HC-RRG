import Transition.GeometryUnion
import Transition.GeometryCut

namespace Transition
noncomputable section
open Classical Finset Real Filter
variable {n d : ℕ}

def JointProperty (d : ℕ) (κ : ℝ) (n : ℕ) (G : P8Hardcore.Graph n) : Prop :=
  ∀ s : ℝ, Scale d s → ∀ S T : Finset (Fin n), Disjoint S T →
    1.9*L d ≤ S.card/N n d → S.card/N n d ≤ 2.02*L d →
    P8Hardcore.cutCount G S T ≤ 0.001*L d*T.card →
    S.card/N n d+(T.card/N n d)/2 ≤
      s+2*κ*(P8Hardcore.cutCount G S S/(2*N n d))+power d (-κ/3)

def jointBad (d : ℕ) (k : ℕ) (S T : Finset (Fin n)) (p : Pairing n d) :=
  (univ.filter fun x : Stub n d => x.1 ∈ S ∧ (p.val x).1 ∈ S).card ≤ k ∧
    ((univ.filter fun x : Stub n d => x.1 ∈ S ∧ (p.val x).1 ∈ T).card:ℝ) ≤
      0.001*L d*T.card

theorem joint_witness {κ s : ℝ} (hd : 0 < d) (hs : Scale d s)
    (p : SimpleFunctionPairing n d) (hf : ¬ JointProperty d κ n (graphOfPairing p).val) :
    jointFailure d s κ (jointBad d) p.val := by
  unfold JointProperty at hf
  push_neg at hf
  obtain ⟨s',hs',S,T,hdis,hlo,hhi,hcross,hfail⟩ := hf
  rw [scale_unique hd hs' hs] at hfail
  let k := (jointEdges (graphOfPairing p).val S S).card
  have hkn : k ≤ n*d := by
    unfold k
    rw [← jointEdges_pairing p S S]
    exact (card_filter_le _ _).trans_eq (by simp)
  have hSn : S.card ≤ n*d := (card_le_univ S).trans (by
    rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hd)
  have hTn : T.card ≤ n*d := (card_le_univ T).trans (by
    rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hd)
  refine ⟨(S.card,T.card,k),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hSn),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hTn),mem_range.mpr (Nat.lt_succ_of_le hkn)⟩⟩,
        hlo,hhi,?_⟩,(S,T),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,hdis⟩,?_⟩
  · rw [← jointEdges_cut] at hfail
    exact hfail
  · change jointBad d k S T p.val
    unfold jointBad
    rw [jointEdges_pairing,jointEdges_pairing,jointEdges_cut]
    exact ⟨le_rfl,hcross⟩

end
end Transition
#print axioms Transition.joint_witness
