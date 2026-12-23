import Transition.RootSpec
import Mathlib.Data.Complex.ExponentialBounds
namespace Transition
open Real Filter Set
noncomputable section
variable {d : ℕ} {s t : ℝ}

theorem scale_eq (hd : 0 < d) (hs : 0 < s) :
    Scale d s ↔ s/2 + Real.log s = 1 + L d := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Scale, and_iff_right hs, Real.log_div (mul_ne_zero (exp_pos _).ne' hd') hs.ne',
    Real.log_mul (exp_pos _).ne' hd', Real.log_exp, L]
  constructor <;> intro hx <;> linarith

theorem scale_unique (hd : 0 < d) (hs : Scale d s) (ht : Scale d t) : s = t := by
  have a := (scale_eq hd hs.1).mp hs
  have b := (scale_eq hd ht.1).mp ht
  rcases lt_trichotomy s t with h|h|h
  · linarith [Real.log_lt_log hs.1 h]
  · exact h
  · linarith [Real.log_lt_log ht.1 h]

theorem log_large {x : ℝ} (hx : 100000000 ≤ x) : Real.log x ≤ 0.001*x := by
  have h : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos h)
  rw [Real.log_sqrt h.le] at h1
  have he := Real.sq_sqrt h.le
  nlinarith [sq_nonneg (Real.sqrt x - 1000)]

theorem scale_exists_bounds (hd : 0 < d) (hl : 100000000 ≤ L d) :
    ∃ s, Scale d s ∧ 1.99 * L d ≤ s ∧ s ≤ 2 * L d := by
  have ha : 0 < 1.99 * L d := by linarith
  have hab : 1.99 * L d ≤ 2 * L d := by linarith
  have c : ContinuousOn (fun s : ℝ => s/2 + Real.log s) (Icc (1.99 * L d) (2 * L d)) :=
    (continuousOn_id.div_const _).add
      (continuousOn_id.log (fun x hx => (ha.trans_le hx.1).ne'))
  have h1 := log_large (x := 1.99 * L d) (by linarith)
  have h2 : 1 ≤ Real.log (2 * L d) := by
    rw [Real.le_log_iff_exp_le (by linarith : 0 < 2 * L d)]
    have h := Real.exp_one_lt_d9
    linarith
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc hab c
    (show 1 + L d ∈ Icc (1.99 * L d / 2 + Real.log (1.99 * L d))
      (2 * L d / 2 + Real.log (2 * L d)) from ⟨by linarith,by linarith⟩)
  exact ⟨s,(scale_eq hd (ha.trans_le hs.1)).mpr e,hs⟩

theorem large_degree : ∀ᶠ d : ℕ in atTop, 0 < d ∧ 100000000 ≤ L d := by
  have ht : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (eventually_gt_atTop 0).and (ht.eventually (eventually_ge_atTop _))

theorem scale_exists_unique : ∀ᶠ d : ℕ in atTop, ∃! s, Scale d s := by
  filter_upwards [large_degree] with d hd
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  exact ⟨s,hs,fun _ ht => scale_unique hd.1 ht hs⟩

end
end Transition
