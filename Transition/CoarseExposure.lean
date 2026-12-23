import Transition.ExposureNumeric
import Transition.RelaxedWindow

namespace Transition.Relaxed
noncomputable section
open Classical Real Finset Filter

theorem insertionLevel_eq {n d i : ℕ} (σ : Bool) (S B : Finset (Fin n)) (p : Pairing n d)
    {η y : ℝ} (hi : i = B.card) :
    insertionLevel σ i η y S B (observe S B σ p) =
      (1-5*η)*((n:ℝ)*exp (-(if σ then (B.card:ℝ) else 0)/N n d)) *
        exp (-h y*((remaining S B p).card/N n d)) := by
  rw [insertionLevel, residual_eq, insertBase, hi, Fintype.card_fin]
  have hθ : theta y = h y := rfl
  rw [hθ, mul_assoc (1-5*η)]
  congr 2
  ring

theorem anchorSize_le_scale {n d : ℕ} {s δ : ℝ} (hN : 0 ≤ N n d)
    (hs : s ≤ 2*L d) (hL : 0 ≤ L d) (hδ : 0 ≤ δ) :
    (⌊(s-δ)*N n d⌋₊:ℝ) ≤ 2*L d*N n d := by
  by_cases h : 0 ≤ (s-δ)*N n d
  · exact (Nat.floor_le h).trans (mul_le_mul_of_nonneg_right
      ((sub_le_self _ hδ).trans hs) hN)
  · rw [Nat.floor_of_nonpos (le_of_not_ge h),Nat.cast_zero]
    exact mul_nonneg (by positivity) hN

set_option maxHeartbeats 1200000 in
theorem coarse_fibers_proved : CoarseFibers := by
  filter_upwards [insertion_degree_budget,large_degree,coarse_tail_budget,
    (neg_power_limit (a:=0.302) (by norm_num)).eventually
      (eventually_le_nhds (show (0:ℝ)<0.1 by norm_num))] with d hd hlarge htail hη' s hs σ
  obtain ⟨hd',hL,hdL,hη⟩ := hd
  have hdp : 0 < d := by omega
  have hdo : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hη₀ : 1000*(L d)^2/d ≤ power d (-0.302) :=
    hη.trans (Real.rpow_le_rpow_of_exponent_le hdo (by norm_num))
  have hs' := (scale_sandwich hlarge.1 hlarge.2 hs).2.1
  have hβ : 0 ≤ log (1.05:ℝ) := log_nonneg (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ),htail] with n hn ht _
  intro b hb j hj i hi S B hSB p _ hg _
  obtain ⟨hpair,hdis⟩ := mem_filter.mp hSB
  obtain ⟨hS,hB⟩ := mem_product.mp hpair
  obtain ⟨hy₁,hy₂,hi'⟩ := window_parameters hn hdp hβ hb le_rfl hj hi
  have hSC := (mem_powersetCard.mp hS).2
  have hBC := (mem_powersetCard.mp hB).2
  have hS' : (S.card:ℝ) ≤ 2*L d*N n d := by
    rw [hSC]
    exact anchorSize_le_scale (by unfold N; positivity) hs' (by linarith)
      (by unfold power; positivity)
  have hB' : (B.card:ℝ) ≤ 0.09*N n d := hBC.symm ▸ hi'
  have h := insertion_numeric S B σ p hdis hn hd' hL hdL hS' hB' hη₀ hη' hy₂ hg
  dsimp only at h
  refine ⟨?_,h.2.trans ?_⟩
  · rw [insertionLevel_eq σ S B p hBC.symm]
    simpa only [neg_div] using h.1
  · have h := ht ((n:ℝ)/2) le_rfl
    simpa only [neg_div,neg_mul] using h

end
end Transition.Relaxed
