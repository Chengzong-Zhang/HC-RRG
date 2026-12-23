import Transition.EscapeSeries

namespace Transition.EscapeMarks
open Real Filter Finset
noncomputable section
set_option maxHeartbeats 1000000

/-- Appendix A. The uniform estimate includes multiplication by r, which
can be as large as twice the logarithm of the degree. -/
theorem escape_series_tail :
    ∀ η : ℝ, 0 < η → ∀ᶠ d in atTop, ∀ F R : ℝ, 0 ≤ F → F ≤ 0.06 →
      0 ≤ R → R ≤ 2*L d →
      |R*(exp F - ∑ i ∈ range (K d+1), F^i/i.factorial)| ≤ η * eps d := by
  intro η hη
  filter_upwards [sharp_degree,geom_log.eventually (eventually_ge_atTop (125000/η))]
    with d r hd F R hF hu hR hR'
  have hL : 0 ≤ L d := by linarith only [r.hL]
  have hlarge : 125000 ≤ L d * η := (div_le_iff₀ hη).mp hd
  have hsmall : 4*L d ≤ η * exp (0.008*L d) := by
    have h := sum_le_exp_of_nonneg (show 0 ≤ 0.008*L d by positivity) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    have hx : (0.008*L d)^2/2 ≤ exp (0.008*L d) := by linarith only [h,hL]
    linarith only [mul_le_mul_of_nonneg_left hx hη.le,mul_le_mul_of_nonneg_right hlarge hL]
  have hb : exp F ≤ (∑ i ∈ range (K d), F^i/i.factorial) + 2*exp (-0.21*L d) := by
    have h1 : F ≤ 1 := by linarith only [hu]
    refine (exp_bound' hF h1 r.ks.1).trans (add_le_add le_rfl ?_)
    have hk : (1:ℝ) ≤ K d := by exact_mod_cast r.ks.1
    have hp : 1 ≤ exp (-0.21*L d)*((K d).factorial:ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (factorial_large r) (exp_nonneg _))
      rw [← exp_add,one_le_exp_iff]
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (pow_le_one₀ hF h1 (n:=K d))
      (show 0 ≤ (K d:ℝ)+1 by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (K d)),hk]
  rw [abs_of_nonneg (mul_nonneg hR (sub_nonneg.mpr (sum_le_exp_of_nonneg hF _)))]
  have hrest : exp F - (∑ i ∈ range (K d+1), F^i/i.factorial) ≤ 2*exp (-0.21*L d) := by
    rw [Finset.sum_range_succ]
    linarith only [hb,show 0 ≤ F^(K d)/(K d).factorial by positivity]
  calc
    _ ≤ 2*L d * (2*exp (-0.21*L d)) := mul_le_mul hR' hrest
      (sub_nonneg.mpr (sum_le_exp_of_nonneg hF _)) (by positivity)
    _ = 4*L d * exp (-0.21*L d) := by ring
    _ ≤ η * exp (0.008*L d) * exp (-0.21*L d) :=
      mul_le_mul_of_nonneg_right hsmall (exp_nonneg _)
    _ = _ := by rw [mul_assoc,← exp_add,eps];congr 2;ring

end
end Transition.EscapeMarks

#print axioms Transition.EscapeMarks.escape_series_tail
