import Transition.FineVariance
import Transition.CoarseExposure

namespace Transition.Relaxed
noncomputable section
open Classical Finset Filter Real

theorem fine_eta_budget {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ d : ℕ in atTop, 1000*(L d)^2/d ≤ B*L d*zeta d ∧ B*L d*zeta d ≤ 0.1 := by
  have hB' : 0 < B := by linarith
  have t : 0 < (0.1/B)^2 := by positivity
  filter_upwards [insertion_degree_budget,(neg_power_limit (a:=0.75) (by norm_num)).eventually
    (eventually_le_nhds t)] with d hd hp
  obtain ⟨h₀,hL,_,hbudget⟩ := hd
  have hd' : 0 < d := by omega
  have hdp : (0:ℝ) < d := Nat.cast_pos.mpr hd'
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hL' : 0 < L d := by linarith
  have hz : 0 ≤ B*L d*zeta d := by unfold zeta; positivity
  have hsq := fine_eta_sq hd' hL' B
  refine ⟨hbudget.trans ?_,(sq_le_sq₀ hz (by norm_num)).mp ?_⟩
  · apply (sq_le_sq₀ (by unfold power; positivity) hz).mp
    rw [hsq,show (power d (-0.75))^2 = power d (-1.5) by
      unfold power; rw [← Real.rpow_mul_natCast hdp.le]; norm_num]
    refine (Real.rpow_le_rpow_of_exponent_le hd₁ (show (-1.5:ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one,inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ hdp.le
    exact (one_le_pow₀ hB).trans (le_mul_of_one_le_right (by positivity) hL)
  · rw [hsq]
    have hrel : L d/d ≤ 1000*(L d)^2/d := by
      apply div_le_div_of_nonneg_right _ hdp.le
      nlinarith only [hL,mul_le_mul_of_nonneg_right hL hL'.le]
    rw [mul_div_assoc]
    calc
      B^2*(L d/d) ≤ B^2*(0.1/B)^2 :=
        mul_le_mul_of_nonneg_left (hrel.trans (hbudget.trans hp)) (sq_nonneg _)
      _ = (0.1:ℝ)^2 := by field_simp

set_option maxHeartbeats 4000000 in
theorem fine_fibers_proved : FineFibers := by
  let C : ℝ := 5000000
  let B₀ := 1024*exp C
  have hC : 0 ≤ C := by norm_num [C]
  have hB₀ : 1 ≤ B₀ := by
    have hc := one_le_exp_iff.mpr hC
    dsimp [B₀]; linarith
  refine ⟨B₀,hB₀,?_⟩
  filter_upwards [insertion_degree_budget,large_degree,fine_eta_budget hB₀,
    fine_logistic,fine_log_scales] with d hdeg hlarge hη hlog hsc s hs b₀ σ hb₀
  obtain ⟨hd,hL,hdL,_⟩ := hdeg
  obtain ⟨_,hell,hℓ₂,hℓ,_⟩ := hsc
  have hd₀ : 0 < d := by omega
  have hL' : 0 < L d := by linarith
  have hd' : (0:ℝ) < d := by positivity
  have hsand := scale_sandwich hd₀ hlarge.2 hs
  have hlogistic : ∀ y ≤ b₀+power d (-0.1), h y ≤
      1/2+log (L d)/L d+1000*(log (L d)/L d)^2 := by
    apply hlog s hs (if σ then 1 else 0) b₀
    cases σ <;> simp_all
  have hβ : 0 ≤ b₀+power d (-0.1) := by
    have hb : 0 < b₀ := by cases σ <;> exact hb₀.1
    exact add_nonneg hb.le (by unfold power; positivity)
  have hslog : s ≤ 2*L d-2*log (L d)+2 := by
    have hl : log (L d) ≤ log s := Real.log_le_log hL' (by linarith only [hsand.1,hL])
    linarith only [(scale_eq hd₀ hs.1).mp hs,hl]
  have hjlim : 5/L d ≤ 0.09 := (div_le_iff₀ hL').mpr (by linarith [hlarge.2])
  filter_upwards [eventually_gt_atTop (0:ℕ),fine_tail_budget hC
    (show 1024*exp C ≤ B₀ from le_rfl) hd₀ hL'] with n hn htail _
  intro b hb j hj i hi S T hST p _ hg _
  obtain ⟨hprod,hdis⟩ := mem_filter.mp hST
  obtain ⟨hS,hT⟩ := mem_product.mp hprod
  have hSC := (mem_powersetCard.mp hS).2
  have hTC := (mem_powersetCard.mp hT).2
  let y := b-j/N n d+((i:ℝ)+1)/N n d
  let η := B₀*L d*zeta d
  let β := (1+exp y)⁻¹
  let w := poolMarkRate S T σ p
  let x := (remaining S T p).card/N n d
  obtain ⟨_,hy,hi'⟩ := window_parameters hn hd₀ hβ hb hjlim hj hi
  have hn' : (0:ℝ) < n := by positivity
  have hN : 0 < N n d := by unfold N; positivity
  have hfocus : 0 ≤ focus d σ := by
    unfold focus
    split <;> simp only [power,zeta] <;> positivity
  have hS' : (S.card:ℝ) ≤ 2*L d*N n d := by
    rw [hSC]
    exact anchorSize_le_scale hN.le hsand.2.1 hL'.le hfocus
  have hT' : (T.card:ℝ) ≤ 0.09*N n d := hTC.symm ▸ hi'
  have hθ' := hlogistic y hy
  have hθ := h_bounds y
  have hu : log (L d)/L d ≤ 1/3013 :=
    (div_le_iff₀ hL').mpr (by linarith [hℓ])
  have hy' : y ≤ log 1.05 := by
    have hnon : 0 ≤ log (L d)/L d := div_nonneg (by linarith) hL'.le
    have hsq := pow_le_pow_left₀ hnon hu 2
    have hcap : h y ≤ 21/41 := by nlinarith only [hθ',hu,hsq]
    unfold h at hcap
    have ht := (div_le_iff₀ (by positivity : 0 < 1+exp y)).mp hcap
    exact exp_le_exp.mp (by rw [exp_log (by norm_num)]; linarith only [ht])
  have h := insertion_numeric S T σ p hdis hn hd hL hdL hS' hT' hη.1 hη.2 hy' hg
  have hlevel := h.1
  clear h
  have hsN : (S.card:ℝ) ≤ s*N n d := by
    rw [hSC]
    by_cases ha : 0 ≤ (s-focus d σ)*N n d
    · exact (Nat.floor_le ha).trans (mul_le_mul_of_nonneg_right (sub_le_self _ hfocus) hN.le)
    · rw [Nat.floor_of_nonpos (le_of_not_ge ha),Nat.cast_zero]
      exact mul_nonneg hs.1.le hN.le
  have hx : x ≤ s :=
    (div_le_iff₀ hN).mpr ((Nat.cast_le.mpr (card_filter_le _ _)).trans hsN)
  obtain ⟨hx',hwr,_,herr⟩ := pool_insert_budget S T σ p hdis hn hd₀ hL hdL hS' hT'
  have herr' : (d:ℝ)*w-x+2*d*w^2 ≤ η := by
    refine herr.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (44:ℝ) ≤ 1000 by norm_num) (sq_nonneg _)) hd'.le).trans hη.1)
  have hηcap : η ≤ 0.1 := hη.2
  have h₁ : (d:ℝ)*w-s ≤ 0.1 := by
    change x ≤ (d:ℝ)*w at hx'
    have hw : 0 ≤ 2*(d:ℝ)*w^2 := by positivity
    nlinarith only [hw,herr',hx,hηcap]
  have h₂ : 4*(d:ℝ)*w^2 ≤ 0.2 := by
    change x ≤ (d:ℝ)*w at hx'
    nlinarith only [hx',herr',hηcap]
  have hθ₁ : h y ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hθ.1.le hθ.2.le 2
  have hvar := short_variance_exponent hL (by linarith : 0 ≤ log (L d))
    (by linarith : log (L d) ≤ L d) hℓ₂ hs.1.le hslog hθ.1.le
    (by norm_num : (0:ℝ) ≤ 1000) hθ'
  have hR : (h y)^2*((d:ℝ)*w)+4*d*w^2 ≤ L d/2+3*log (L d)/2+C := by
    have ht := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (h y))
    unfold C
    nlinarith only [hvar,ht,hθ₁,h₂]
  have hβ₀ : 0 ≤ β := by dsimp [β]; positivity
  have hβ₁ : β ≤ 1 := by
    dsimp only [β]
    rw [inv_eq_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith [exp_pos y])
  have hβeq : 1-β = h y := by unfold β h; field_simp <;> ring
  have htail' := exposureTailBound_sharp S T σ hdis p (η:=η)
    (R:=L d/2+3*log (L d)/2+C) hβ₀ hβ₁ hwr (by rw [hβeq]; exact hR)
  have hη₀ : 0 ≤ η := by dsimp [η,zeta]; positivity
  have hbase : 1/d ≤ η/4 := by
    have hL₂ : 1 ≤ (L d)^2 := by nlinarith only [hL,sq_nonneg (L d-1)]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    calc
      (1/(d:ℝ))*4 = 4/d := by ring
      _ ≤ 1000*(L d)^2/d := div_le_div_of_nonneg_right (by linarith only [hL₂]) hd'.le
      _ ≤ η := hη.1
  have hsparse : (S.card:ℝ) ≤ η/4*(n*exp (-(T.card:ℝ)/N n d)) := by
    have h₁ : (T.card:ℝ)/N n d ≤ 0.09 := (div_le_iff₀ hN).mpr hT'
    have h₂ : 0.91 ≤ exp (-(T.card:ℝ)/N n d) := by
      have ht : -0.09 ≤ -(T.card:ℝ)/N n d := by simpa only [neg_div] using neg_le_neg h₁
      linarith only [ht,Real.add_one_le_exp (-(T.card:ℝ)/N n d)]
    have h₃ : 2*L d ≤ (0.91/4*1000)*(L d)^2 := by
      nlinarith only [hL,mul_le_mul_of_nonneg_right hL hL'.le]
    have hh := (div_le_div_of_nonneg_right h₃ hd'.le).trans_eq
      (show (0.91/4*1000)*(L d)^2/d = (0.91/4)*(1000*(L d)^2/d) by ring)
    have hbudget : 2*L d/d ≤ η/4*0.91 := hh.trans
      ((mul_le_mul_of_nonneg_left hη.1 (by norm_num)).trans_eq (by ring))
    calc
      _ ≤ 2*L d*N n d := hS'
      _ = (2*L d/d)*n := by unfold N; ring
      _ ≤ (η/4*0.91)*n := mul_le_mul_of_nonneg_right hbudget hn'.le
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hn'.le)
          (show 0 ≤ η/4 by positivity) using 1 <;> ring
  have hk := (candidate_good_bound S T σ p hdis hn hd hη₀ hηcap hbase hT' hsparse hg).2
  refine ⟨?_,htail'.trans (by simpa only [η,neg_mul,neg_div,mul_assoc] using htail _ hk)⟩
  rw [insertionLevel_eq σ S T p hTC.symm]
  simpa only [neg_div] using hlevel

end
end Transition.Relaxed
