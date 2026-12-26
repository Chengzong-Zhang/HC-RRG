import Transition.CoarseExposure

namespace HC_RRG.Insertion

open Classical Finset Filter Real Transition Transition.Relaxed
open scoped Topology

noncomputable section

def varianceScale (s bMax : ℝ) : ℝ := Real.exp (s * (h bMax) ^ 2)

private theorem logistic_le {x y : ℝ} (hxy : x ≤ y) : h x ≤ h y := by
  unfold h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [Real.exp_le_exp.mpr hxy]

/-- The last-exposure estimate retains the logistic variance scale at the
upper activity endpoint. It works for any anchor up to the first-moment scale. -/
theorem insertion_tail_at_end {n d : ℕ} {s bMax y η : ℝ} {σ : Bool}
    (S B : Finset (Fin n)) (p : Pairing n d)
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 1000 ≤ d) (hL : 1 ≤ L d)
    (hdL : 3 * L d / d ≤ 0.0007)
    (hs : 0 ≤ s) (hsL : s ≤ 2 * L d) (hS : (S.card : ℝ) ≤ s * N n d)
    (hB : (B.card : ℝ) ≤ 0.09 * N n d)
    (hη : 1000 * (L d) ^ 2 / d ≤ η) (hη' : η ≤ 0.01)
    (hy : y ≤ bMax) (hg : firstGood B σ η (observe S B σ p)) :
    exposureTailBound S B σ p ((1 + Real.exp y)⁻¹) η ≤
      ((n : ℝ) * d + 1) * Real.exp (-(n : ℝ) * η ^ 2 / (12 * varianceScale s bMax)) := by
  let x := (remaining S B p).card / N n d
  let w := poolMarkRate S B σ p
  let β := (1 + Real.exp y)⁻¹
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := by positivity
  have hN : 0 < N n d := by unfold N; positivity
  have hL₀ : 0 ≤ L d := by linarith
  have hη₀ : 0 ≤ η := (by positivity : 0 ≤ 1000 * (L d) ^ 2 / d).trans hη
  have hS' := hS.trans (mul_le_mul_of_nonneg_right hsL hN.le)
  obtain ⟨hx, hw, _, herr⟩ := pool_insert_budget S B σ p hSB hn hd₀ hL hdL hS' hB
  change x ≤ (d : ℝ) * w at hx
  have hxS : x ≤ s := (div_le_iff₀ hN).mpr ((Nat.cast_le.mpr (card_filter_le _ _)).trans hS)
  have herr' : (d : ℝ) * w - x + 2 * d * w ^ 2 ≤ η :=
    herr.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (44 : ℝ) ≤ 1000 by norm_num) (sq_nonneg _)) hd'.le).trans hη)
  have hβ₀ : 0 ≤ β := by unfold β; positivity
  have hβ₁ : β ≤ 1 := by
    unfold β
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos y).le)
  have hβeq : 1 - β = h y := by unfold β h; field_simp <;> ring
  have hθ := h_bounds y
  have hθSq : (h y) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hθ.1.le hθ.2.le 2
  have hθSq' := pow_le_pow_left₀ hθ.1.le (logistic_le hy) 2
  have hErr₀ : 0 ≤ (d : ℝ) * w - x := sub_nonneg.mpr hx
  have hsq : 0 ≤ 2 * (d : ℝ) * w ^ 2 := by positivity
  have hvar : (1 - β) ^ 2 * ((d : ℝ) * w) + 4 * d * w ^ 2 ≤ s * (h bMax) ^ 2 + 1 := by
    rw [hβeq]
    have h1 := mul_le_mul_of_nonneg_right hθSq hErr₀
    have h2 := mul_le_mul_of_nonneg_right hxS (sq_nonneg (h y))
    have h3 := mul_le_mul_of_nonneg_left hθSq' hs
    nlinarith only [h1, h2, h3, herr', hη', hsq, hErr₀]
  have hL₂ : 1 ≤ (L d) ^ 2 := by nlinarith only [hL, sq_nonneg (L d - 1)]
  have hbase : 1 / (d : ℝ) ≤ η / 4 := by
    have ht := div_le_div_of_nonneg_right
      (show (4 : ℝ) ≤ 1000 * (L d) ^ 2 by linarith only [hL₂]) hd'.le
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    convert ht.trans hη using 1 <;> ring
  have hSparse : (S.card : ℝ) ≤ (η / 4) * (n * Real.exp (-(B.card : ℝ) / N n d)) := by
    have hsmall : (0.91 : ℝ) ≤ Real.exp (-(B.card : ℝ) / N n d) := by
      have h₁ : (B.card : ℝ) / N n d ≤ 0.09 := (div_le_iff₀ hN).mpr hB
      have h₂ : -0.09 ≤ -(B.card : ℝ) / N n d := by simpa only [neg_div] using neg_le_neg h₁
      linarith only [h₂, Real.add_one_le_exp (-(B.card : ℝ) / N n d)]
    have hBudget : 2 * L d / d ≤ η / 4 * 0.91 := by
      have hLd : L d ≤ (L d) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hL hL₀]
      have h₁ := div_le_div_of_nonneg_right
        (show 2 * L d ≤ (0.91 / 4 * 1000) * L d ^ 2 by linarith only [hLd, hL₂]) hd'.le
      calc
        _ ≤ _ := h₁
        _ = (0.91 / 4) * (1000 * (L d) ^ 2 / d) := by ring
        _ ≤ (0.91 / 4) * η := mul_le_mul_of_nonneg_left hη (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ 2 * L d * N n d := hS'
      _ = (2 * L d / d) * n := by unfold N; ring
      _ ≤ (η / 4 * 0.91) * n := mul_le_mul_of_nonneg_right hBudget (by positivity)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall
          (Nat.cast_nonneg n)) (show 0 ≤ η / 4 by positivity) using 1 <;> ring
  have hCandidates :=
    (candidate_good_bound S B σ p hSB hn hd hη₀ (hη'.trans (by norm_num)) hbase hB hSparse hg).2
  have hExp : Real.exp (s * (h bMax) ^ 2 + 1) ≤ 3 * varianceScale s bMax := by
    rw [Real.exp_add, varianceScale, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  refine (exposureTailBound_sharp S B σ hSB p hβ₀ hβ₁ hw hvar).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
  calc
    _ = ((n : ℝ) / 2) * η ^ 2 / (2 * (3 * varianceScale s bMax)) := by ring
    _ ≤ ((candidateVertices S B σ p).card : ℝ) * η ^ 2 /
        (2 * (3 * varianceScale s bMax)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCandidates (sq_nonneg _))
        (by unfold varianceScale; positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hExp (by norm_num))

end
end HC_RRG.Insertion

#print axioms HC_RRG.Insertion.insertion_tail_at_end
