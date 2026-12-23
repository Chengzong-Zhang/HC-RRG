import Transition.GeometryVacancyFieldTrial
import Transition.GeometryVacancyFieldRates
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ} {β l t : ℝ}

theorem log_small {v u : ℝ} (hv : |v-1| ≤ u) (hu : u ≤ 1/2) : |log v| ≤ 2*u := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hv
  have hp : 0 < v := by linarith
  have h₂ : v⁻¹ ≤ 1+2*u := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [h₀,mul_le_mul_of_nonneg_left h₀ (abs_nonneg _ |>.trans hv),
      mul_le_mul_of_nonneg_left hu (abs_nonneg _ |>.trans hv)]
  exact abs_le.mpr ⟨by linarith [one_sub_inv_le_log_of_pos hp],
    by linarith [log_le_sub_one_of_pos hp]⟩

theorem r0_lower (w : Wide d β) {B R : ℝ} (hb : B ≤ (1+β/5)*L d)
    (hr : |R/(d*exp (-B))-1| ≤ 7*power d (-β/3)) :
    power d (-β/5)/2 ≤ R := by
  have hd := w.toReady.hp
  have h₀ : 1/2 ≤ R/(d*exp (-B)) := by linarith [(abs_le.mp hr).1,w.small_relative]
  rw [le_div_iff₀ (by positivity)] at h₀
  have h₁ : power d (-β/5) ≤ d*exp (-B) := by
    rw [power,rpow_def_of_pos hd]
    conv_rhs => rw [← exp_log hd,← exp_add]
    rw [exp_le_exp]
    unfold L at hb
    linarith
  linarith

theorem exterior_distance (w : Wide d β) {B R M x : ℝ}
    (hl : 0 < l) (hm : 0 < M) (hm' : M ≤ 2*L d) (hr : 0 < R)
    (hx : exterior d (log l) B x)
    (hR : |R/(d*exp (-B))-1| ≤ 7*power d (-β/3))
    (hj : log (l*R/M) ≤ M+radius d β)
    (hj' : M^2-radius d β ≤ M*log (l*R/M)) : |M-x| ≤ power d (-β/5) := by
  have hd := w.toReady.hp
  have hh := exterior_log w.toReady.hd hx
  have he : log (l*R/M)-(x+log x-log M) = log (R/(d*exp (-B))) := by
    rw [log_div (mul_pos hl hr).ne' hm.ne',log_mul hl.ne' hr.ne',
      log_div hr.ne' (mul_pos hd (exp_pos _)).ne',log_mul hd.ne' (exp_pos _).ne',log_exp]
    unfold L at hh
    linarith
  have hδ : 0 ≤ 14*power d (-β/3) := by unfold power; positivity
  refine le_trans (f_distance hx.1 hm hj hj' ?_ hδ) (w.distance_error hm')
  rw [he]
  linarith only [log_small hR w.small_relative]

theorem trial_l1 [Nonempty (Outside H)] (w : Wide d β) (W : Window d β G H l p t)
    (h : 2*L d*t ≤ power d (-β)*scaled ((d:ℝ)/n) (exteriorVacancy G H p t)) :
    let R := exteriorVacancy G H p t
    let m := exteriorWeight H p
    scaled ((d:ℝ)/n) (fun i => |comparison R m i-m i|) ≤ power d (-β/5) := by
  intro R m
  have hh := (trial_estimates W h).2.2.trans (w.l1_error W.lowmass)
  exact le_of_sq_le_sq hh (rpow_nonneg w.toReady.hp.le _)

theorem trial_distance [Nonempty (Outside H)] (w : Wide d β) (W : Window d β G H l p (trunc d β))
    (hb : B d H p ≤ (1+β/5)*L d) {x : ℝ} (hx : exterior d (log l) (B d H p) x)
    (hr : |scaled ((d:ℝ)/n) (exteriorVacancy G H p (trunc d β))/(d*exp (-B d H p))-1| ≤
      7*power d (-β/3)) : |M d H p-x| ≤ power d (-β/5) := by
  have h₀ := r0_lower w hb hr
  have h₁ := w.middle_test.trans (mul_le_mul_of_nonneg_left h₀ (rpow_nonneg w.toReady.hp.le _))
  obtain ⟨h₂,h₃,_⟩ := trial_estimates W h₁
  have hρ := div_pos w.toReady.hp (Nat.cast_pos.mpr W.hn : (0:ℝ) < n)
  have hm : 0 < M d H p := by
    rw [← weight_mass]
    exact mul_pos hρ (sum_pos (fun i _ => (W.eqs.sites i.val).1) univ_nonempty)
  have hd := w.toReady.hp
  exact exterior_distance w W.eqs.activity hm W.lowmass
    ((by unfold power; positivity : 0 < power d (-β/5)/2).trans_le h₀) hx hr h₂ h₃

end
end Transition.Field
#print axioms Transition.Field.trial_distance
#print axioms Transition.Field.trial_l1

