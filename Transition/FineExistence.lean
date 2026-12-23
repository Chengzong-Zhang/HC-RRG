import Transition.FineSecond
namespace Transition.Fine
open Real Finset Relaxed
noncomputable section
open Classical
variable {n d m : ℕ}

theorem fine_existence (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (h : Range n d m) :
    1 / (4*momentPoly n d m) ≤ uniformFunctionPairingProb n d (fun p => 0 < anchorCount m p) := by
  let D := momentPoly n d m
  let μ := anchorMean n d m
  let Y := fun p : Pairing n d => passCount select m p
  let M := (Fintype.card (Pairing n d):ℝ)
  have hm : 0 < μ := anchor_mean_pos he (h.half hn).le
  have hD : 0 < D := momentPoly_pos _ _ _
  have hy : 1/2 * μ ≤ (∑ p, Y p) / M := pass_mean select (h.pass hn hd)
  have hb : (∑ p, Y p ^ 2) / M ≤ D * μ ^ 2 := select_second hn hd he h
  have hw (p : Pairing n d) :
      4*D*μ*Y p ≤ Y p^2 + (2*D*μ)^2*(if 0 < anchorCount m p then (1:ℝ) else 0) := by
    split
    · nlinarith only [sq_nonneg (Y p - 2*D*μ)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*D*μ)
        ((pass_le select p m).trans (le_of_not_gt ‹_›))).trans (by simp [sq_nonneg])
  have ha := div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) fun p _ => hw p) (show 0 ≤ M by unfold M; positivity)
  rw [← mul_sum,sum_add_distrib,← mul_sum,add_div,mul_div_assoc,mul_div_assoc] at ha
  rw [pairingProb_as_mean]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos (by positivity : 0 < 2*D) hm))
  rw [show (2*D*μ)^2 * (1 / (4*momentPoly n d m)) = D * μ^2 by
    change (2*D*μ)^2 * (1/(4*D)) = _
    field_simp <;> ring]
  change D * μ^2 ≤ (2*D*μ)^2 * ((∑ p, if 0 < anchorCount m p then (1:ℝ) else 0)/M)
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*D*μ)]
end
end Transition.Fine
