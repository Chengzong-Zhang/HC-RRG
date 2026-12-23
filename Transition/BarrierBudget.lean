import Transition.GeometryWindow
import Transition.Scales
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

def majorant (d : ℕ) (c : ℝ) := power d (-min 0.0005 (2*c))
def budget (d : ℕ) (c : ℝ) := 200000*((L d)^2*majorant d c)

theorem budget_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d => budget d c) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 2
    (by positivity : (0:ℝ) < min 0.0005 (2*c))).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 200000
  rw [mul_zero] at ht
  refine ht.congr (fun d => ?_)
  unfold budget majorant power L
  simp only [Function.comp_apply,Real.rpow_neg (Nat.cast_nonneg d),div_eq_mul_inv]
  norm_cast

variable {d : ℕ} {s b a v c : ℝ}

theorem majorant_le (hd : 1 < d) (hc : 0 < c) : majorant d c ≤ 1 := by
  unfold majorant power
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd.le)
  exact neg_nonpos.mpr (by positivity)

theorem majorant_bounds (hd : 1 < d) (c : ℝ) {x : ℝ} (hx : x ≤ -(0.0005:ℝ)) :
    power d x ≤ majorant d c := by
  unfold power majorant
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd.le)
    (hx.trans (neg_le_neg (min_le_left _ _)))

theorem majorant_shift (hd : 1 < d) (c b : ℝ) :
    shift d c b ≤ majorant d c := by
  unfold shift
  split
  · exact majorant_bounds hd c (by norm_num)
  · unfold majorant power
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd.le)
      (by linarith [min_le_right (0.0005:ℝ) (2*c)])

theorem majorant_error (hd : 1 < d) (hl : 1 ≤ L d) (hv : power d (-0.24) ≤ v) (c : ℝ) :
    layerError d v ≤ majorant d c * height d v := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hv' : 0 < v := lt_of_lt_of_le (by unfold power; positivity) hv
  have hL : 0 < L d := by linarith
  apply (div_le_iff₀ (by unfold height; positivity : 0 < height d v)).mp
  unfold layerError
  split
  · exact (fine_error hd hv).trans ((div_le_self (by unfold power; positivity) hl).trans
      (majorant_bounds hd c (by norm_num)))
  · next hn =>
      exact (coarse_error hd (le_of_not_ge hn)).trans
        ((div_le_self (by unfold power; positivity) (Real.one_le_sqrt.mpr hl)).trans
          (majorant_bounds hd c (by norm_num)))

theorem majorant_budget (hl : 1 ≤ L d) (c : ℝ) : 560*majorant d c ≤ budget d c := by
  unfold budget
  have hp : 0 ≤ majorant d c := by unfold majorant power; positivity
  linarith only [mul_le_mul_of_nonneg_right (show (560:ℝ) ≤ 200000*(L d)^2 by nlinarith) hp]

end
end Transition
