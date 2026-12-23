import Transition.ExposureTail

namespace Transition
noncomputable section
open Classical Finset P8Hardcore
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)

theorem weighted_exposure_failure (hp : noInternalPairs S p) (hSB : Disjoint S B)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η) :
    let R := univ.map (remainingStubs S B σ p hSB)
    let M := Fintype.card (remainingPool S B σ p)
    let w := (R.card : ℝ)/M
    let m := (1-(1-β)*w)^d
    let m₂ := (1-(1-β^2)*w)^d
    let k : ℝ := (candidateVertices S B σ p).card
    (∑ q : ExposureAndIndependent S B σ p,
      if (∑ v : {v // v ∈ candidateVertices S B σ p}, β^(stubHits S B σ p R q.val v.val)) ≤
        (1-η)*k*m then (1:ℝ) else 0) /
        Fintype.card (ExposureAndIndependent S B σ p) ≤
      ((M:ℝ)+1) * Real.exp (-k*η^2*m^2/(2*m₂)) := by
  dsimp only
  let R := univ.map (remainingStubs S B σ p hSB)
  let M := Fintype.card (remainingPool S B σ p)
  let w := (R.card:ℝ)/M
  let k : ℝ := (candidateVertices S B σ p).card
  let m := (1-(1-β)*w)^d
  let a := (1-η)*k*m
  let bad (Z : Finset (remainingPool S B σ p)) :=
    (∑ v : {v // v ∈ candidateVertices S B σ p},
      β^(Z ∩ univ.map (candidateStubs S B σ p v.val v.property)).card) ≤ a
  have he (q : ExposureAndIndependent S B σ p) :
      (if (∑ v : {v // v ∈ candidateVertices S B σ p}, β^(stubHits S B σ p R q.val v.val)) ≤ a
      then (1:ℝ) else 0) = if bad (R.map (exposurePartnerMap S B σ p hp q)) then 1 else 0 := by
    simp only [bad,candidate_hit_count]
  have hM : R.card ≤ M := by
    rw [← card_map (exposurePartnerMap S B σ p hp ⟨p,rfl,hp⟩)]
    exact card_le_univ _
  have hw : w ∈ Set.Icc 0 1 := by
    by_cases h : M = 0
    · simp [w,h]
    · exact ⟨by positivity,(div_le_one
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (Nat.cast_le.mpr hM)⟩
  change (∑ q : ExposureAndIndependent S B σ p,
    if (∑ v : {v // v ∈ candidateVertices S B σ p}, β^(stubHits S B σ p R q.val v.val)) ≤ a
    then (1:ℝ) else 0) / _ ≤ _
  simp only [he]
  refine (exposure_mark_penalty S B σ p hp hSB bad).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [markLaw,bad,a,k,m,w,M,R,Finset.powerset_univ] using
    marked_candidates_tail S B σ p hβ hw hη

end
end Transition
