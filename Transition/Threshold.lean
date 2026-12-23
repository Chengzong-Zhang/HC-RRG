import Transition.ScaleRoot
import Transition.Turn
namespace Transition
open Real Filter Set
noncomputable section
variable {d : ℕ} {s : ℝ}

theorem turn_bounds (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s) (ht : s ≤ 2 * L d) :
    ∃ b, Turn d s b ∧ 1/L d ≤ b := by
  have hl' : 0 < L d := by linarith
  have ha : 0 < 1/L d := by positivity
  have hb : 1/L d ≤ 0.001 := (div_le_iff₀ hl').mpr (by linarith)
  have hma : 0.04 < Real.log 1.05 := by
    have he := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.05 by norm_num)
    norm_num at he
    linarith
  have hpos : 0 < s := by linarith
  obtain ⟨m,hm,hmin⟩ := slope_minimum hl' s
  have hlo : 0 < m (1/L d) := by
    obtain ⟨x,hx,he,_⟩ := hmin (1/L d)
    have hx0 := ha.trans_le hx.1
    have hx1 := hx.2.trans (show 4/L d ≤ 0.1 from (div_le_iff₀ hl').mpr (by linarith))
    have h1 : h (1/L d - x) ≤ 1/2 := by
      unfold h
      have h2 : exp (1/L d - x) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hx.1)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [he, slope]
    linarith [mul_le_mul_of_nonneg_left h1 hpos.le, Real.log_le_sub_one_of_pos hx0]
  have hhi : m 0.04 < 0 := by
    have hx : 1/L d ∈ Icc (1/L d) (4/L d) :=
      ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) hl'.le⟩
    have h1 : 0.508 ≤ h (0.04 - 1/L d) := by
      unfold h
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (0.04-1/L d)]
    obtain ⟨_,_,_,hbound⟩ := hmin 0.04
    apply lt_of_le_of_lt (hbound _ hx)
    rw [slope, one_div, Real.log_inv]
    rw [one_div] at ha h1
    linarith [log_large hl, mul_le_mul_of_nonneg_left h1 hpos.le]
  obtain ⟨b,hb',h0⟩ := intermediate_value_Icc'
    (show 1/L d ≤ 0.04 by linarith) hm.continuousOn (show (0:ℝ) ∈ Icc (m 0.04) (m (1/L d)) from
      ⟨hhi.le,hlo.le⟩)
  obtain ⟨x,hx,hval,hmin'⟩ := hmin b
  exact ⟨b,⟨ha.trans_le hb'.1,hb'.2.trans_lt hma,
    fun y hy => h0.symm.le.trans (hmin' y hy),⟨x,hx,hval.symm.trans h0⟩⟩,hb'.1⟩

theorem thresholds_proved : Thresholds := by
  filter_upwards [large_degree] with d hd
  obtain ⟨s,hs,hlo,hhi⟩ := scale_exists_bounds hd.1 hd.2
  refine ⟨⟨s,hs,fun t ht => scale_unique hd.1 ht hs⟩,fun t ht => ?_⟩
  have he := scale_unique hd.1 ht hs
  subst t
  obtain ⟨b,hb,_⟩ := turn_bounds hd.2 hlo hhi
  exact ⟨b,hb,fun _ hc => turn_unique hd.2 hlo hc hb⟩

theorem fast_window_contains_one :
    ∀ᶠ d : ℕ in atTop, ∀ s b, Scale d s → Turn d s b → power d (-0.24) ≤ b := by
  filter_upwards [large_degree] with d hd s b hs hb
  obtain ⟨t,ht,hlo,hhi⟩ := scale_exists_bounds hd.1 hd.2
  have he := scale_unique hd.1 ht hs
  subst t
  obtain ⟨c,hc,hlc⟩ := turn_bounds hd.2 hlo hhi
  have he' := turn_unique hd.2 hlo hc hb
  subst c
  refine le_trans ?_ hlc
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hl := hd.2
  have hL : 0 < L d := by linarith
  have hh : Real.log (L d) ≤ L d * 0.24 := by linarith [log_large hl]
  have h' := Real.exp_le_exp.mpr hh
  rw [Real.exp_log hL] at h'
  unfold power
  rw [Real.rpow_neg hd'.le, one_div, Real.rpow_def_of_pos hd']
  exact inv_anti₀ hL h'

end
end Transition
