import Transition.GeometrySite

namespace Transition
noncomputable section
open P8Hardcore Finset Real Classical
variable {n d : ℕ} {G : Graph n} {s C b : ℝ}

/-- R2 1581, 1612–1624 on a finite graph. -/
theorem joint_field_profile (hprop : JointProperty d (jointKappa C) n G)
    (hd : 0 < d) (hL : 100000000 ≤ L d) (hN : 1 ≤ N n d) (hs : Scale d s)
    (hC : 1 ≤ C) (hb : exp b ≤ 1.05)
    (S T : Finset (Fin n)) (hST : Disjoint S T) (z : Fin n → ℝ)
    (hz : ∀ i ∈ S, jointSmall C*(∑ j ∈ S, adjacencyEntry G i j) ≤ z i)
    (hp : ∀ i ∈ S, jointSmall C ≤ h (b-z i))
    (hq : ∀ i ∈ T, h (b-z i) ≤ 2*jointSmall C)
    (hc : cutCount G S T ≤ 0.001*L d*T.card)
    (hu : (∑ i ∈ T, h (b-z i))/N n d ≤ 0.001*L d) :
    let B := ((∑ i ∈ S, h (b-z i)) + ∑ i ∈ T, h (b-z i))/N n d
    let r := (S.card:ℝ)/N n d
    let u := (T.card:ℝ)/N n d
    r ≤ 2.01*L d ∧
      (0.985*L d ≤ B → 1.9*L d ≤ r ∧ 0.48 ≤ h b ∧ r+u < 10*L d ∧
        B ≤ h b*s+power d (-jointKappa C/3)) := by
  intro B r u
  obtain ⟨hdeg,hbudget⟩ := joint_field_budget hC hb S T z hz hp hq hN
  have hk := (jointKappa_range hC).1
  have hr := joint_upper_count hprop hd hL hN hk (joint_degree_budget hC) S hdeg
  have hr' : r ≤ 2.01*L d := hr
  have hN' : 0 < N n d := by linarith
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hu₀ : 0 ≤ u := by unfold u; positivity
  refine ⟨hr',fun hB => ?_⟩
  have hθ : h b ≤ 0.514 := by
    rw [h,div_le_iff₀ (by positivity : 0 < 1+exp b)]
    linarith
  have hsite (i : Fin n) (hi : i ∈ S) : h (b-z i) ≤ h b := by
    have hn : 0 ≤ ∑ j ∈ S, adjacencyEntry G i j :=
      sum_nonneg fun _ _ => by unfold adjacencyEntry; split <;> norm_num
    exact (joint_site_loss hC hb hn (hz i hi) (hp i hi)).2.trans
      (sub_le_self _ (by positivity))
  have hsum : B ≤ h b*r+0.001*L d := by
    have ht := sum_le_sum hsite
    rw [sum_const,nsmul_eq_mul,mul_comm] at ht
    unfold B r
    rw [add_div,← mul_div_assoc]
    exact add_le_add (div_le_div_of_nonneg_right ht hN'.le) hu
  have hlo : 1.9*L d ≤ r := by
    linarith only [hB,hsum,hL,mul_le_mul_of_nonneg_right hθ hr₀]
  have hθ' : 0.48 ≤ h b := by
    by_contra! hh
    linarith only [hB,hsum,hL,hr',mul_le_mul_of_nonneg_right hh.le hr₀]
  have hj := hprop s hs S T hST hlo (hr.trans (by linarith)) hc
  have ht : cutCount G S S ≤ (jointDegree C:ℝ)*S.card := by
    have hh := sum_le_sum hdeg
    rw [sum_const,nsmul_eq_mul,mul_comm] at hh
    exact hh
  have ht' : 0 ≤ cutCount G S S := by
    rw [← jointEdges_cut]
    positivity
  have ht'' : cutCount G S S/(2*N n d) ≤ (jointDegree C:ℝ)*r/2 := by
    refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2*N n d)).trans_eq ?_
    unfold r
    ring
  exact ⟨hlo,hθ',joint_profile_upper hC hd hL hs hlo
    (div_nonneg ht' (by positivity)) hu₀ ht'' hj hθ' (by linarith) hbudget⟩

end
end Transition
#print axioms Transition.joint_field_profile
