import Transition.GeometrySupportBudget

namespace Transition
noncomputable section
open P8Hardcore Finset Real Classical

theorem joint_site_loss {C b z k : ℝ} (hC : 1 ≤ C) (hb : exp b ≤ 1.05)
    (hk : 0 ≤ k) (hz : jointSmall C*k ≤ z) (hp : jointSmall C ≤ h (b-z)) :
    k ≤ (jointDegree C:ℝ) ∧ h (b-z) ≤ h b - (jointSmall C)^2*k/3 := by
  have ha : 0 < jointSmall C := by
    have hC' : 0 < C+1 := by linarith
    unfold jointSmall
    positivity
  have hz' : 0 ≤ z := (mul_nonneg ha.le hk).trans hz
  have hp' : h (b-z) ≤ exp (b-z) := div_le_self (exp_pos _).le (by linarith [exp_pos (b-z)])
  have hθ : 1/3 ≤ 1-h b := by
    rw [h,le_sub_comm,div_le_iff₀ (by positivity : 0 < 1+exp b)]
    linarith
  have he : h b-h (b-z) = h (b-z)*(1-h b)*(exp z-1) := by
    unfold h
    rw [exp_sub]
    field_simp
    ring
  constructor
  · have hu : exp z ≤ 1.05/jointSmall C := by
      rw [le_div_iff₀ ha,mul_comm]
      have hh := hp.trans hp'
      rw [exp_sub,le_div_iff₀ (exp_pos _)] at hh
      exact hh.trans hb
    have hz'' := (Real.le_log_iff_exp_le (by positivity : 0 < 1.05/jointSmall C)).mpr hu
    exact ((le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hz.trans hz'')).trans (Nat.le_ceil _)
  · have hf := mul_le_mul hp hθ (by norm_num) (ha.le.trans hp)
    have hg : jointSmall C*k ≤ exp z-1 := hz.trans (by linarith [Real.add_one_le_exp z])
    have hh := mul_le_mul hf hg (mul_nonneg ha.le hk) (by
      have hh' := ha.le.trans hp
      have hu : 0 ≤ 1-h b := by linarith
      positivity)
    linarith only [he,hh]


variable {n d : ℕ} {G : Graph n} {κ s K : ℝ}

theorem joint_field_budget {C b : ℝ} (hC : 1 ≤ C) (hb : exp b ≤ 1.05)
    (S T : Finset (Fin n)) (z : Fin n → ℝ)
    (hz : ∀ i ∈ S, jointSmall C*(∑ j ∈ S, adjacencyEntry G i j) ≤ z i)
    (hp : ∀ i ∈ S, jointSmall C ≤ h (b-z i))
    (hq : ∀ i ∈ T, h (b-z i) ≤ 2*jointSmall C)
    (hN : 1 ≤ N n d) :
    (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry G i j ≤ (jointDegree C:ℝ)) ∧
    ((∑ i ∈ S, h (b-z i)) + ∑ i ∈ T, h (b-z i))/N n d ≤
      h b*(S.card/N n d) - (2/3)*(jointSmall C)^2*(cutCount G S S/(2*N n d))
      + 2*jointSmall C*(T.card/N n d) := by
  have hN' : 0 < N n d := by linarith
  have hk (i : Fin n) : 0 ≤ ∑ j ∈ S, adjacencyEntry G i j :=
    sum_nonneg fun _ _ => by unfold adjacencyEntry; split <;> norm_num
  have hsite (i : Fin n) (hi : i ∈ S) :=
    joint_site_loss hC hb (hk i) (hz i hi) (hp i hi)
  refine ⟨fun i hi => (hsite i hi).1,?_⟩
  have hs := sum_le_sum (s:=S) (fun i hi => (hsite i hi).2)
  have ht := sum_le_sum (s:=T) hq
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum] at hs
  rw [sum_const,nsmul_eq_mul] at ht
  refine (div_le_div_of_nonneg_right (add_le_add hs ht) hN'.le).trans_eq ?_
  unfold cutCount
  ring

end
end Transition
#print axioms Transition.joint_field_budget
