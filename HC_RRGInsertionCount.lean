import Transition.RelaxedLowerFamily
import Transition.RelaxedPartition

namespace HC_RRG.Insertion

open Classical Finset Filter Real P8Hardcore Transition Transition.Relaxed

noncomputable section

def exteriorCountRate (d : ℕ) (A : ℝ) : ℝ :=
  A * (1 + Real.log ((d : ℝ) / A))

/-- An entropy bound that tends to zero with the layer cutoff A. The tilt
uses A/Δ, which retains the dependence needed for very short layers. -/
theorem firstFamily_entropy {n d : ℕ} (hd : 0 < d) {A : ℝ}
    (hA : 0 < A) (hcap : A ≤ 0.09) :
    ((firstFamily n d A).card : ℝ) ≤ Real.exp (N n d * exteriorCountRate d A) := by
  let k := ⌊A * N n d⌋₊
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : 0 ≤ N n d := by unfold N; positivity
  have hk := Nat.floor_le (show 0 ≤ A * N n d from mul_nonneg hA.le hN)
  have hkn : k ≤ n := Nat.cast_le.mp (hk.trans
    ((mul_le_of_le_one_left hN (by linarith)).trans (div_le_self (by positivity) hd₁)))
  have htilt : 1 ≤ (d : ℝ) / A := (le_div_iff₀ hA).mpr (by linarith)
  have htiltPos : 0 < (d : ℝ) / A := by positivity
  have hs := card_biUnion_le (s := range (k + 1))
    (t := fun i => powersetCard i (univ : Finset (Fin n)))
  simp only [card_powersetCard, card_univ, Fintype.card_fin] at hs
  have hc : ((firstFamily n d A).card : ℝ) ≤ ∑ i ∈ range (k + 1), (n.choose i : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hs
  have hb := truncated_binomial hkn htilt (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [one_pow, mul_one] at hb
  have hterm : (1 / ((d : ℝ) / A) + 1) ^ n ≤ Real.exp (A * N n d) := by
    have he : 1 / ((d : ℝ) / A) = A / (d : ℝ) := by rw [one_div, inv_div]
    rw [he, show A * N n d = n * (A / (d : ℝ)) by unfold N; ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  refine hc.trans (hb.trans ((mul_le_mul_of_nonneg_left hterm (by positivity)).trans ?_))
  rw [← exp_log htiltPos, ← exp_nat_mul, ← exp_add, exp_le_exp]
  have hlog := Real.log_nonneg htilt
  have hklog := mul_le_mul_of_nonneg_right hk hlog
  unfold exteriorCountRate
  linarith only [hklog,
    show N n d * (A * (1 + Real.log ((d : ℝ) / A))) =
      A * N n d * Real.log ((d : ℝ) / A) + A * N n d by ring]

/-- The first exposure holds uniformly over all exterior sets with the
size-sensitive entropy budget. -/
theorem enough_whp_entropy {d : ℕ} (hd : 1000 ≤ d) {A η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (hA : 0 < A) (hcap : A ≤ 0.09)
    (hcost : 32 * exteriorCountRate d A ≤ (d : ℝ) * η ^ 2) :
    WithHighProbabilityDegree d fun _ G => Enough G d A η := by
  have hd' : 0 < d := by omega
  apply function_pairing_whp d _ (fun n p => ∃ B ∈ firstFamily n d A, firstFailure η B p)
  · intro n p hf
    unfold Enough at hf
    push_neg at hf
    obtain ⟨B, hB, hi, h⟩ := hf
    exact ⟨B, (first_family_mem B hA.le).mpr hB, no_pairs p B hi,
      fun hg => not_le.mpr h ((enough_iff p ∅ B).mp hg)⟩
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    poly_decay d (by positivity : 0 < η ^ 2 / 32) (by positivity : 0 < ε / 2)]
    with n hn ht _
  have hN : 0 < N n d := by unfold N; positivity
  have hh := union_prob (firstFamily n d A) (d := d) (firstFailure η)
    (fun B hB => first_tail hn hd hη hη' B (((first_family_mem B hA.le).mp hB).trans
      (mul_le_mul_of_nonneg_right hcap hN.le)))
  refine hh.trans ((mul_le_mul_of_nonneg_right (firstFamily_entropy hd' hA hcap)
    (by positivity)).trans ?_)
  rw [mul_left_comm, ← exp_add]
  have hNscale : N n d * d = n := div_mul_cancel₀ _ (by positivity)
  have hExp : N n d * exteriorCountRate d A + -((n : ℝ) * η ^ 2 / 16) ≤
      -(η ^ 2 / 32) * n := by
    linarith only [mul_le_mul_of_nonneg_left hcost hN.le, congrArg (· * η ^ 2) hNscale]
  have hPoly : (n : ℝ) * d + 1 ≤ ((n : ℝ) * d + 1) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) * d) : 1 ≤ (n : ℝ) * d + 1)
      (by decide : 1 ≤ 4)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hPoly (by norm_num : (0 : ℝ) ≤ 2))
    (exp_le_exp.mpr hExp) (exp_nonneg _) (by positivity)).trans ?_
  linarith

end
end HC_RRG.Insertion

#print axioms HC_RRG.Insertion.enough_whp_entropy
