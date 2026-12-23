import Transition.ExposureUniform
import Transition.ExposureGroups
import Transition.InjectionSubset
import Transition.Marking

namespace Transition
noncomputable section
open Classical P8Hardcore
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)

/-- After conditioning on the record and independence of S, marks at the
partners of the stubs of R have a uniform fixed-size law in the pool. -/
theorem exposure_mark_uniform (hp : noInternalPairs S p) (hSB : Disjoint S B)
    (event : Finset (remainingPool S B σ p) → Prop) :
    let R := Finset.univ.map (remainingStubs S B σ p hSB)
    (∑ q : ExposureAndIndependent S B σ p,
      if event (R.map (exposurePartnerMap S B σ p hp q)) then (1:ℝ) else 0) /
        Fintype.card (ExposureAndIndependent S B σ p) =
      uniformSubsetProb Finset.univ R.card event := by
  dsimp only
  let R := Finset.univ.map (remainingStubs S B σ p hSB)
  let F (Z : Finset (remainingPool S B σ p)) : ℝ := if event Z then 1 else 0
  letI : Nonempty (remainingSource S B σ p ↪ remainingPool S B σ p) :=
    ⟨exposurePartnerMap S B σ p hp ⟨p,rfl,hp⟩⟩
  change (∑ q : ExposureAndIndependent S B σ p,
    F (R.map (exposurePartnerMap S B σ p hp q))) / _ = _
  rw [exposure_uniform_partners S B σ p hp (fun e => F (R.map e)),uniform_injection_subset R F]
  unfold F uniformSubsetProb
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]

theorem exposure_mark_penalty (hp : noInternalPairs S p) (hSB : Disjoint S B)
    (event : Finset (remainingPool S B σ p) → Prop) :
    let R := Finset.univ.map (remainingStubs S B σ p hSB)
    let M := Fintype.card (remainingPool S B σ p)
    let w := (R.card:ℝ)/M
    (∑ q : ExposureAndIndependent S B σ p,
      if event (R.map (exposurePartnerMap S B σ p hp q)) then (1:ℝ) else 0) /
        Fintype.card (ExposureAndIndependent S B σ p) ≤
      ((M:ℝ)+1) * ∑ Z ∈ (Finset.univ : Finset (remainingPool S B σ p)).powerset,
        if event Z then bernoulliWeight Finset.univ (fun _ => w) Z else 0 := by
  dsimp only
  rw [exposure_mark_uniform S B σ p hp hSB event]
  let R := Finset.univ.map (remainingStubs S B σ p hSB)
  let e := exposurePartnerMap S B σ p hp ⟨p,rfl,hp⟩
  have hR : R.card ≤ (Finset.univ : Finset (remainingPool S B σ p)).card := by
    rw [← Finset.card_map e]
    exact Finset.card_le_card (Finset.subset_univ _)
  simpa only [Finset.card_univ] using
    uniformSubsetProb_le_bernoulli (Finset.univ : Finset (remainingPool S B σ p)) hR event

end
end Transition
