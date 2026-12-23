import Transition.ExposureCounts
import Transition.MarkBlocks
import Transition.InsertionMoments

namespace Transition
noncomputable section
open Classical Finset P8Hardcore
open private P8Hardcore.markSlices P8Hardcore.bernoulliWeight_sum_univ
  P8Hardcore.mem_markSlices from P8Hardcore.UntouchedGroups
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)

def allCandidateStubs :
    ({v // v ∈ candidateVertices S B σ p} × Fin d) ↪ remainingPool S B σ p :=
  ⟨fun x => candidateStubs S B σ p x.1.val x.1.property x.2,
    fun x y he => by
      have hv := congrArg (fun a : remainingPool S B σ p => a.val.val.1) he
      have hk := congrArg (fun a : remainingPool S B σ p => a.val.val.2) he
      exact Prod.ext (Subtype.ext hv) hk⟩

theorem candidate_slice_card (v : {v // v ∈ candidateVertices S B σ p})
    (Z : Finset (remainingPool S B σ p)) :
    (P8Hardcore.markSlices (restrictMarks (allCandidateStubs S B σ p) Z) v).card =
      (Z ∩ (univ.map (candidateStubs S B σ p v.val v.property))).card := by
  let e := candidateStubs S B σ p v.val v.property
  let T := P8Hardcore.markSlices (restrictMarks (allCandidateStubs S B σ p) Z) v
  have h (i : Fin d) : i ∈ T ↔ e i ∈ Z := by
    simp only [T,P8Hardcore.mem_markSlices,restrictMarks,mem_filter,mem_univ,true_and]
    rfl
  have he : T.map e = Z ∩ univ.map e := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(h i).mp hi,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
    · intro hx
      obtain ⟨hz,hx⟩ := mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨i,(h i).mpr hz,rfl⟩
  rw [← he,card_map]

set_option maxHeartbeats 1200000 in
theorem marked_candidates_tail {β w η : ℝ} (hβ : 0 < β) (hw : w ∈ Set.Icc 0 1)
    (hη : 0 ≤ η) :
    let m := (1-(1-β)*w)^d
    let m₂ := (1-(1-β^2)*w)^d
    let k : ℝ := (candidateVertices S B σ p).card
    (∑ Z : Finset (remainingPool S B σ p),
      if (∑ v : {v // v ∈ candidateVertices S B σ p},
        β^(Z ∩ univ.map (candidateStubs S B σ p v.val v.property)).card) ≤ (1-η)*k*m
      then markLaw w Z else 0) ≤ Real.exp (-k*η^2*m^2/(2*m₂)) := by
  dsimp only
  let K := {v // v ∈ candidateVertices S B σ p}
  let m := (1-(1-β)*w)^d
  let m₂ := (1-(1-β^2)*w)^d
  let k : ℝ := (candidateVertices S B σ p).card
  let a := (1-η)*k*m
  let U (Q : Finset (Fin d)) := β^Q.card
  let F (Q : K → Finset (Fin d)) := if (∑ v, U (Q v)) ≤ a then (1:ℝ) else 0
  let e := allCandidateStubs S B σ p
  let G := fun Z => F (P8Hardcore.markSlices Z)
  have hm : (∑ X : Finset (Fin d), markLaw w X * U X) = m := by
    have h := mark_vertex_moment (univ : Finset (Fin d)) univ (subset_refl _) w β
    simpa only [markLaw,U,m,Finset.inter_univ,Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] using h
  have hm₂ : (∑ X : Finset (Fin d), markLaw w X * (U X)^2) = m₂ := by
    have h := mark_vertex_second (univ : Finset (Fin d)) univ (subset_refl _) w β
    simpa only [markLaw,U,m₂,Finset.inter_univ,Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] using h
  have hpos : 0 < m₂ := by
    unfold m₂
    apply pow_pos _ _
    by_cases h : w = 0
    · simp [h]
    · have wpos := lt_of_le_of_ne hw.1 (Ne.symm h)
      have := mul_pos (sq_pos_of_pos hβ) wpos
      nlinarith only [this,hw.2]
  calc
    _ = ∑ Z, markLaw w Z * G (restrictMarks e Z) := by
      apply sum_congr rfl
      intro Z _
      have he : (∑ v : K, U (P8Hardcore.markSlices (restrictMarks e Z) v)) =
          ∑ v : K, β^(Z ∩ univ.map (candidateStubs S B σ p v.val v.property)).card := by
        apply sum_congr rfl
        intro v _
        exact congrArg (β^·) (candidate_slice_card S B σ p v Z)
      dsimp only [G,F]
      rw [he]
      change (if (∑ v : K, β^(Z ∩ univ.map (candidateStubs S B σ p v.val v.property)).card) ≤ a
        then markLaw w Z else 0) = _
      split <;> simp
    _ = ∑ Z, markLaw w Z * G Z := markLaw_embedded e w G
    _ = ∑ Q : K → Finset (Fin d), (∏ v, markLaw w (Q v))* F Q := by
      refine (markLaw_grouped w F).trans ?_
      exact sum_congr
        (congrArg (fun I : Fintype (K → Finset (Fin d)) => @univ _ I)
          (Subsingleton.elim _ _)) (fun _ _ => rfl)
    _ ≤ _ := by
      have h := weighted_insertion_tail (K:=K) (markLaw w) U
        (fun _ => bernoulliWeight_nonneg _ _ (fun _ => hw) _)
        (fun _ => pow_nonneg hβ.le _) (P8Hardcore.bernoulliWeight_sum_univ w) η hη (hm₂.symm ▸ hpos)
      rw [hm,hm₂,Fintype.card_coe] at h
      refine le_trans (le_of_eq ?_) h
      apply sum_congr
        (congrArg (fun I : Fintype (K → Finset (Fin d)) => @univ _ I)
          (Subsingleton.elim _ _))
      intro Q _
      unfold F a k
      split <;> simp

end
end Transition
