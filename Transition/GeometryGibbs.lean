import Transition.GeometryCross
import Transition.GeometryApplication

namespace Transition
open P8Hardcore Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ} {G : Graph n} {s C b : ℝ}

/-- The t=1/2 lower half of (cr:weighted) after clearing the vertex averages. -/
def JointWeightedLower (C : ℝ) (d : ℕ) (G : Graph n) :=
  ∀ T : Finset (Fin n), ∀ v : Fin n → ℝ,
  (∀ i ∈ T, 0 ≤ v i ∧ v i ≤ 2*jointSmall C) →
  let X := ∑ i ∈ T, v i
  (1/2)*(X/N n d)*X - 8*C*jointSmall C*L d*X ≤
    ∑ i ∈ T, v i*(∑ j ∈ T, adjacencyEntry G i j * v j)

theorem joint_moderate_mass (hC : 1 ≤ C) (hL : 0 < L d)
    (hweight : JointWeightedLower C d G) (T : Finset (Fin n)) (v : Fin n → ℝ)
    (hv : ∀ i ∈ T, 0 ≤ v i ∧ v i ≤ 2*jointSmall C)
    (hrow : ∀ i ∈ T, ∑ j ∈ T, adjacencyEntry G i j*v j ≤ 0.001*jointSmall C*L d) :
    (∑ i ∈ T, v i)/N n d ≤ 0.001*L d := by
  let X := ∑ i ∈ T, v i
  have hx : 0 ≤ X := sum_nonneg fun i hi => (hv i hi).1
  rcases hx.eq_or_lt with h|h
  · change X/N n d ≤ _
    rw [← h,zero_div]
    positivity
  have h₁ := sum_le_sum (s:=T) (fun i hi =>
    mul_le_mul_of_nonneg_left (hrow i hi) (hv i hi).1)
  rw [← sum_mul] at h₁
  have h₂ : (1/2)*(X/N n d)-8*C*jointSmall C*L d ≤ 0.001*jointSmall C*L d := by
    apply le_of_mul_le_mul_right _ h
    rw [sub_mul,mul_comm (0.001*jointSmall C*L d)]
    exact (hweight T v hv).trans h₁
  have ha : jointSmall C ≤ 0.000001 :=
    (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by linarith)
  have hCa : C*jointSmall C ≤ 0.000001 := by
    unfold jointSmall
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < C+1)]
    linarith
  change X/N n d ≤ _
  linarith only [h₂,mul_le_mul_of_nonneg_right ha hL.le,
    mul_le_mul_of_nonneg_right hCa hL.le,hL]

theorem joint_profile_from_gibbs (hC : 1 ≤ C) :
    ∀ᶠ d in atTop, ∀ {n : ℕ} {G : Graph n} {s b : ℝ},
    JointProperty d (jointKappa C) n G → JointWeightedLower C d G →
    1 ≤ N n d → Scale d s → exp b ≤ 1.05 →
    ∀ S T : Finset (Fin n), Disjoint S T → ∀ z : Fin n → ℝ,
    (∀ i ∈ S, jointSmall C ≤ h (b-z i)) →
    (∀ i ∈ T, power d (-(jointSmall C/10000))/2 ≤ h (b-z i) ∧
      h (b-z i) ≤ 2*jointSmall C) →
    (∀ i, (∑ j, adjacencyEntry G i j*h (b-z j)) ≤ z i) →
    let B := ((∑ i ∈ S, h (b-z i)) + ∑ i ∈ T, h (b-z i))/N n d
    let r := (S.card:ℝ)/N n d
    let u := (T.card:ℝ)/N n d
    r ≤ 2.01*L d ∧
      (0.985*L d ≤ B → 1.9*L d ≤ r ∧ 0.48 ≤ h b ∧ r+u < 10*L d ∧
        B ≤ h b*s+power d (-jointKappa C/3)) := by
  filter_upwards [large_degree,joint_beta_degree hC] with d hd hβ n G s b hprop hw hN hs hb S T hST z hp hq hz
  have hL : 0 < L d := by linarith [hd.2]
  have ha : 0 < jointSmall C := by
    have hc : 0 < C+1 := by linarith
    unfold jointSmall
    positivity
  have hn (i j : Fin n) : 0 ≤ adjacencyEntry G i j := by unfold adjacencyEntry; split <;> norm_num
  have hv (i : Fin n) : 0 ≤ h (b-z i) := by unfold h; positivity
  have hsub (U : Finset (Fin n)) (i : Fin n) :
      (∑ j ∈ U, adjacencyEntry G i j*h (b-z j)) ≤ z i :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun j _ _ => mul_nonneg (hn i j) (hv j))).trans (hz i)
  have h₁ (i : Fin n) : jointSmall C*(∑ j ∈ S, adjacencyEntry G i j) ≤ z i := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (hsub S i)
    intro j hj
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hp j hj) (hn i j)
  have h₂ (i : Fin n) (hi : i ∈ T) : ∑ j ∈ S, adjacencyEntry G i j ≤ 0.001*L d :=
    hβ _ _ _ hb (hq i hi).1 (h₁ i)
  have h₃ (i : Fin n) (hi : i ∈ T) :
      ∑ j ∈ T, adjacencyEntry G i j*h (b-z j) ≤ 0.001*jointSmall C*L d := by
    have h₄ := hβ _ (z i/jointSmall C) _ hb (hq i hi).1 (mul_div_cancel₀ _ ha.ne').le
    exact (hsub T i).trans (((div_le_iff₀ ha).mp h₄).trans_eq (by ring))
  exact joint_field_profile hprop hd.1 hd.2 hN hs hC hb S T hST z
    (fun i _ => h₁ i) hp (fun i hi => (hq i hi).2)
    (joint_cross_degree S T h₂)
    (joint_moderate_mass hC hL hw T (fun i => h (b-z i))
      (fun i hi => ⟨hv i,(hq i hi).2⟩) h₃)

end
end Transition
#print axioms Transition.joint_profile_from_gibbs
