import Transition.GeometrySupportBudget

namespace Transition
open P8Hardcore Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ} {G : Graph n} {s C b : ℝ}

theorem joint_beta_degree (hC : 1 ≤ C) :
    ∀ᶠ d in atTop, ∀ z k b : ℝ, exp b ≤ 1.05 →
      power d (-(jointSmall C/10000))/2 ≤ h (b-z) →
      jointSmall C * k ≤ z → k ≤ 0.001*L d := by
  have ha : 0 < jointSmall C := by
    have hc : 0 < C+1 := by linarith
    unfold jointSmall
    positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large_degree,ht.eventually (eventually_ge_atTop (2000/jointSmall C))]
    with d hd hL z k b hb hp hz
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have hr : 2000/jointSmall C ≤ L d := hL
  have h₁ := (div_le_iff₀ ha).mp hr
  have h₂ : power d (-(jointSmall C/10000))/2 ≤ exp (b-z) :=
    hp.trans (div_le_self (exp_pos _).le (by linarith [exp_pos (b-z)]))
  have h₃ := Real.log_le_log (by unfold power; positivity : 0 < power d (-(jointSmall C/10000))/2) h₂
  rw [Real.log_div (by unfold power; positivity) (by norm_num),power,
    Real.log_rpow hd',Real.log_exp,← show L d = Real.log d from rfl] at h₃
  have h₄ : b ≤ 0.05 := by linarith [add_one_le_exp b]
  apply le_of_mul_le_mul_left _ ha
  linarith only [h₁,h₃,h₄,hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem joint_cross_degree (S T : Finset (Fin n))
    (hdeg : ∀ i ∈ T, ∑ j ∈ S, adjacencyEntry G i j ≤ 0.001*L d) :
    cutCount G S T ≤ 0.001*L d*T.card := by
  have hs (i j : Fin n) : adjacencyEntry G i j = adjacencyEntry G j i := by
    unfold adjacencyEntry
    rw [G.adj_comm]
  unfold cutCount
  rw [sum_comm]
  have ht := sum_le_sum hdeg
  rw [sum_const,nsmul_eq_mul,mul_comm] at ht
  refine le_trans (le_of_eq ?_) ht
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hs _ _))

end
end Transition
#print axioms Transition.joint_beta_degree
