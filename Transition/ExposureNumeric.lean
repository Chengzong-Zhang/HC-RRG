import Transition.CandidateMean
import Transition.ExposureScale

namespace Transition
noncomputable section
open Classical Finset Real Filter
variable {n d : ℕ}

theorem insertion_numeric (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 1000 ≤ d) (hL : 1 ≤ L d)
    (hdL : 3*L d/d ≤ 0.0007) (hS : (S.card:ℝ) ≤ 2*L d*N n d)
    (hB : (B.card:ℝ) ≤ 0.09*N n d)
    {η y : ℝ} (hη : 1000*(L d)^2/d ≤ η) (hη' : η ≤ 0.1) (hy : y ≤ log 1.05)
    (hg : firstGood B σ η (observe S B σ p)) :
    let β := (1+exp y)⁻¹
    let x := (remaining S B p).card / N n d
    let a := (if σ then (B.card:ℝ) else 0)/N n d
    (1-5*η)*((n:ℝ)*exp (-a))*exp (-h y*x) ≤
      (1-η)*(candidateVertices S B σ p).card*insertionMean S B σ p β ∧
    exposureTailBound S B σ p β η ≤
      ((n:ℝ)*d+1)*exp (-(n:ℝ)/2*η^2/(2*exp (0.53*L d))) := by
  let β := (1+exp y)⁻¹
  let x := (remaining S B p).card / N n d
  let a := (if σ then (B.card:ℝ) else 0)/N n d
  have hd₀ : 0 < d := by omega
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd₀
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hN : 0 < N n d := by unfold N; positivity
  have hη₀ : 0 ≤ η := (by positivity : 0 ≤ 1000*(L d)^2/d).trans hη
  have hL₂ : 1 ≤ (L d)^2 := by nlinarith only [hL,sq_nonneg (L d-1)]
  have hLd : L d ≤ (L d)^2 :=
    (by simpa only [one_mul,pow_two] using
      mul_le_mul_of_nonneg_right hL (show 0 ≤ L d by linarith))
  have hbase : 1/d ≤ η/4 := by
    have ht := div_le_div_of_nonneg_right
      (show (4:ℝ) ≤ 1000*(L d)^2 by linarith only [hL₂]) hd'.le
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    convert ht.trans hη using 1 <;> ring
  have hsparse : (S.card:ℝ) ≤ (η/4)*(n*exp (-(B.card:ℝ)/N n d)) := by
    have hsmall : 0.91 ≤ exp (-(B.card:ℝ)/N n d) := by
      have h₁ : (B.card:ℝ)/N n d ≤ 0.09 := (div_le_iff₀ hN).mpr hB
      have h₂ : -0.09 ≤ -(B.card:ℝ)/N n d := by simpa only [neg_div] using neg_le_neg h₁
      linarith only [h₂,Real.add_one_le_exp (-(B.card:ℝ)/N n d)]
    have hbudget :
        2*L d/d ≤ η/4*0.91 := by
      have h₁ := div_le_div_of_nonneg_right
        (show 2*L d ≤ (0.91/4*1000)*L d^2 by nlinarith only [hLd,hL₂]) hd'.le
      calc
        _ ≤ _ := h₁
        _ = (0.91/4)*(1000*(L d)^2/d) := by ring
        _ ≤ (0.91/4)*η := mul_le_mul_of_nonneg_left hη (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ 2*L d*N n d := hS
      _ = (2*L d/d)*n := by unfold N; ring
      _ ≤ (η/4*0.91)*n := mul_le_mul_of_nonneg_right hbudget hn'.le
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hn'.le)
          (show 0 ≤ η/4 by positivity) using 1 <;> ring
  obtain ⟨hk,hk'⟩ := candidate_good_bound S B σ p hSB hn hd hη₀ hη' hbase hB hsparse hg
  obtain ⟨hx,hw,hdp,he⟩ := pool_insert_budget S B σ p hSB hn hd₀ hL hdL hS hB
  have herr : (d:ℝ)*poolMarkRate S B σ p-x+2*d*(poolMarkRate S B σ p)^2 ≤ η :=
    he.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (44:ℝ) ≤ 1000 by norm_num) (sq_nonneg _)) hd'.le).trans hη)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβ' : β ≤ 1 := by
    dsimp only [β]
    rw [inv_eq_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith [exp_pos y])
  have hβ₀ : 1-21/41 ≤ β := by
    have hz := (exp_le_exp.mpr hy).trans_eq (exp_log (by norm_num))
    dsimp only [β]
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hz])
  have hθ : 1-β = h y := by unfold β h; field_simp <;> ring
  have hmean := insertionMean_lower S B σ p hβ hβ' hw herr hx
  rw [hθ] at hmean
  refine ⟨?_,(exposureTailBound_coarse S B σ hSB p hβ₀ hβ' hw hdp).trans ?_⟩
  · exact insertion_test_le_mean hη₀ (by linarith) (show 0 ≤ (n:ℝ)*exp (-a) by positivity)
      (exp_pos (-h y*x)).le (by simpa only [a,neg_div] using hk) hmean
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith only [hk']) (sq_nonneg η)

end
end Transition
