import Transition.BarrierRelative
import Transition.BarrierBudget
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {s b a v c : ℝ}

theorem barrier_nonneg (d : ℕ) (s b : ℝ) : 0 ≤ barrier d s b :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num : (0:ℝ)≤0.09)
    (fun _ => le_max_right _ _)

theorem budget_nonneg (d : ℕ) (c : ℝ) : 0 ≤ budget d c := by
  unfold budget majorant power
  positivity

theorem shift_cost (hd : 1 < d) (hc : Critical d s b a) (hlog : 10 ≤ Real.log (L d))
    (hv : power d (-0.24) ≤ v) (hu : b+v ≤ 0.1) (h : 0 < c) :
    let w := shift d c (b+v)
    barrier d s (b+v+w) + 3*w*max (v+w) 0 ≤
      barrier d s (b+v) + budget d c*barrier d s (b+v) := by
  let w := shift d c (b+v)
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hv' : 0 < v := lt_of_lt_of_le (by unfold power; positivity) hv
  have hw : 0 < w := by unfold w shift power; split <;> positivity
  have h1 := majorant_le hd h
  have ht := barrier_nonneg d s (b+v)
  dsimp only
  rw [max_eq_left (add_pos hv' hw).le]
  rcases le_total v (0.005/L d) with hs|hs
  · have hw' : w/v ≤ majorant d c := by
      have he : w = power d (-0.2405) := if_pos
        ((add_le_add le_rfl hs).trans (hc.tight hlog))
      rw [he]
      exact (delta_ratio hd hv).trans (majorant_bounds hd c le_rfl)
    have h2 : w ≤ v := (div_le_one hv').mp (hw'.trans h1)
    refine (barrier_small hc hv' hs hw h2).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ ht))
    exact (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ)≤560)).trans
      (majorant_budget (by linarith [hc.hl] : 1 ≤ L d) c)
  · have hw' : w ≤ majorant d c := majorant_shift hd c _
    refine (barrier_large hc hs hu hw (hw'.trans h1)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ht))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (sq_nonneg _)) (by norm_num)

theorem layer_cost (hd : 1 < d) (hc : Critical d s b a)
    (hv : power d (-0.24) ≤ v) (hu : b+v ≤ 0.1) (c : ℝ) :
    layerError d v ≤ budget d c * barrier d s (b+v) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hv' : 0 < v := lt_of_lt_of_le (by unfold power; positivity) hv
  have hl : 1 ≤ L d := by linarith [hc.hl]
  have hm : 0 ≤ majorant d c := by unfold majorant power; positivity
  have ht := barrier_nonneg d s (b+v)
  rcases le_total v (0.005/L d) with hs|hs
  · have hh := barrier_lower (zoom_window hc hv'
      (hs.trans (div_le_div_of_nonneg_right (by norm_num) hc.pos.le)))
    refine (majorant_error hd hl hv c).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hh hm,
      mul_le_mul_of_nonneg_right (majorant_budget hl c) ht, mul_nonneg hm ht]
  · have he : layerError d v ≤ majorant d c := by
      unfold layerError
      split
      · have hz : zeta d ≤ power d (-0.5) := by
          unfold zeta power
          exact Real.rpow_le_rpow_of_nonpos hp
            (le_mul_of_one_le_right hp.le hl) (by norm_num)
        exact hz.trans (majorant_bounds hd c (by norm_num))
      · exact majorant_bounds hd c (by norm_num)
    refine he.trans ?_
    have hh := barrier_floor hc hs hu
    unfold budget
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hc.pos.le hm),
      mul_le_mul_of_nonneg_right hl hm, hm]

end
end Transition
