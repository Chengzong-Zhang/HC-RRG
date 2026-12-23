import Transition.GeometryVacancyRates
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

structure Large (d : ℕ) : Prop where
  hd : 2 ≤ d
  hL : 100000000 ≤ L d
  slack : 1000000000*L d^22 ≤ power d 0.0001

theorem large : ∀ᶠ d in atTop, Large d := by
  filter_upwards [large_degree,eventually_ge_atTop 2,Vacancy.slack (by norm_num : (0:ℝ)<0.0001/11)]
    with d hd hd' hs
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have h := pow_le_pow_left₀ (by positivity) hs.le 11
  unfold power at h
  rw [← Real.rpow_mul_natCast hp.le,show (0.0001/11:ℝ)*(↑(11:ℕ)) = 0.0001 by norm_num] at h
  change _ ≤ power d 0.0001 at h
  exact ⟨hd',hd.2,by linarith only [h,pow_nonneg (by linarith [hd.2] : 0 ≤ L d) 22]⟩

namespace Large
variable (r : Large d)
include r
theorem pos : 0 < d := by have := r.hd; omega
theorem one : (1:ℝ) ≤ d := by exact_mod_cast r.pos
theorem hp : 0 < (d:ℝ) := by linarith [r.one]
theorem hl : 1 ≤ L d := by linarith [r.hL]
theorem grow {j : ℕ} (hj : j ≤ 22) {a : ℝ} (ha : 0.0001 ≤ a) :
    1000000000*L d^j ≤ power d a :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r.hl hj) (by norm_num : (0:ℝ) ≤ 1000000000)).trans
    (r.slack.trans (rpow_le_rpow_of_exponent_le r.one ha))

theorem cost : 0 ≤ cap d 0.0004 ∧ cap d 0.0004 ≤ 1/2 ∧
    6*L d*cap d 0.0004+1/d < power d (-0.9991)/1000 := by
  have h := cap_rates r.hd r.hL (by norm_num : (0:ℝ) < 0.0005) (by norm_num)
    (by linarith only [r.grow (by decide : 2 ≤ 22) (by norm_num : (0.0001:ℝ) ≤ 0.0005),
      one_le_pow₀ r.hl (n:=2)]) (by norm_num : (0:ℝ) ≤ 0.0004) (by norm_num)
  rwa [show (-1+0.0004+0.0005:ℝ) = -0.9991 by norm_num] at h

theorem cost_rate {x y z : ℝ} (h : z ≤ x+y) (h' : -0.9991+x ≤ y) :
    6*L d*cap d 0.0004+1/d <
      (power d y)^2/(8*(power d z+power d x*power d y)) := by
  have hm : power d z ≤ power d x*power d y := by
    unfold power
    rw [← rpow_add r.hp]
    exact rpow_le_rpow_of_exponent_le r.one h
  have hh : power d (-0.9991)*power d x ≤ power d y := by
    unfold power
    rw [← rpow_add r.hp]
    exact rpow_le_rpow_of_exponent_le r.one h'
  have h₀ : 0 < power d (-0.9991) := rpow_pos_of_pos r.hp _
  have hy : 0 < power d y := rpow_pos_of_pos r.hp _
  have hx : 0 < power d x := rpow_pos_of_pos r.hp _
  have hz : 0 < power d z := rpow_pos_of_pos r.hp _
  refine r.cost.2.2.trans_le ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hm h₀.le,mul_le_mul_of_nonneg_right hh hy.le,
    sq_nonneg (power d y)]

end Large
end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.Large.cost_rate

