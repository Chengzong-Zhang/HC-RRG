import Transition.GeometryValley
import Transition.BarrierShift
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {d : ℕ} {s b a m v w x : ℝ}

theorem slope_endpoint (hd : 0 < d) (hl : 100000000 ≤ L d)
    (hs : Scale d s) (hb : 0 ≤ b) (hu : b ≤ 0.05) :
    0 < slope d s 0.09 b := by
  have he := Real.add_one_le_exp (-(b-0.09))
  rw [Real.exp_neg] at he
  have ht := mul_le_mul_of_nonneg_right he (Real.exp_pos (b-0.09)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at ht
  have hh : h (b-0.09) ≤ 0.495 := by
    unfold h
    rw [div_le_iff₀ (by positivity)]
    nlinarith [exp_pos (b-0.09)]
  unfold slope
  linarith [mul_le_mul_of_nonneg_left hh hs.1.le,
    (scale_sandwich hd hl hs).2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.09)]

structure ValleyRoots (d : ℕ) (s b l r : ℝ) : Prop where
  lo : 0 < l
  lr : l < r
  hi : r < 0.09
  left : slope d s l b = 0
  right : slope d s r b = 0
  neg : ∀ x ∈ Ioo l r, slope d s x b < 0
  pos : ∀ x ∈ Ioc (0:ℝ) 0.09, x < l ∨ r < x → 0 < slope d s x b

theorem slope_cont (d : ℕ) (s b : ℝ) {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (fun x => slope d s x b) (Icc u v) :=
  fun x hx => (slope_x_deriv d s b (hu.trans_le hx.1)).continuousAt.continuousWithinAt

theorem roots_exist (hc : Critical d s b a) (hv : 0 < v) (hu : b+v ≤ 0.05) :
    ∃ l r, ValleyRoots d s (b+v) l r := by
  have hb := add_pos hc.hb.1 hv
  have hp := hc.pos
  have hl := hc.hl
  have hs := hc.hs
  obtain ⟨m,hm⟩ := valley_exists hc.hd hl hs hb.le (by linarith : b+v ≤ 0.1)
  have ha := hc.ha.2.trans ((div_le_iff₀ hp).mpr (by linarith) : 4/L d ≤ 0.09)
  have he := slope_upper_shift hl (scale_sandwich hc.hd hl hs).1 hc.hb.1.le hv
    (by linarith : b+v ≤ 0.1) ⟨hc.positive,ha⟩
  have ha' : slope d s a (b+v) < 0 := by linarith [hc.hz,mul_pos hp hv]
  have hm' : slope d s m (b+v) < 0 := by
    rcases le_total a m with h|h
    · exact (hm.left.antitoneOn ⟨hc.positive,h⟩ ⟨hm.mp,le_rfl⟩ h).trans_lt ha'
    exact (hm.right.monotoneOn ⟨le_rfl,hm.mu.le⟩ ⟨h,ha⟩ h).trans_lt ha'
  let t := min m (exp (-s))
  have ht : 0 < t := lt_min hm.mp (exp_pos _)
  have ht' : t ≤ m := min_le_left _ _
  have htlog := Real.log_le_log ht (show t ≤ exp (-s) from min_le_right _ _)
  rw [Real.log_exp] at htlog
  have htpos : 0 < slope d s t (b+v) := by
    unfold slope
    linarith [mul_le_of_le_one_right hs.1.le (h_bounds (b+v-t)).2.le,hm.mu]
  have hpos := slope_endpoint hc.hd hl hs hb.le hu
  obtain ⟨l,hl',el⟩ := intermediate_value_Icc' ht' (slope_cont d s (b+v) ht)
    (show (0:ℝ) ∈ Icc (slope d s m (b+v)) (slope d s t (b+v)) from ⟨hm'.le,htpos.le⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc hm.mu.le (slope_cont d s (b+v) hm.mp)
    (show (0:ℝ) ∈ Icc (slope d s m (b+v)) (slope d s 0.09 (b+v)) from ⟨hm'.le,hpos.le⟩)
  have h0 := ht.trans_le hl'.1
  have h1 : l < m := lt_of_le_of_ne hl'.2 (by rintro rfl; linarith)
  have h2 : m < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  have h3 : r < 0.09 := lt_of_le_of_ne hr.2 (by rintro e; rw [e] at er; linarith)
  refine ⟨l,r,h0,h1.trans h2,h3,el,er,?_,?_⟩
  · intro x hx
    rcases le_total x m with h|h
    · exact (hm.left ⟨h0,h1.le⟩ ⟨h0.trans hx.1,h⟩ hx.1).trans_eq el
    exact (hm.right ⟨h,hx.2.le.trans hr.2⟩ hr hx.2).trans_eq er
  · intro x hx h
    rcases h with h|h
    · exact el.symm.trans_lt (hm.left ⟨hx.1,h.le.trans h1.le⟩ ⟨h0,h1.le⟩ h)
    exact er.symm.trans_lt (hm.right hr ⟨h2.le.trans h.le,hx.2⟩ h)

end
end Transition
