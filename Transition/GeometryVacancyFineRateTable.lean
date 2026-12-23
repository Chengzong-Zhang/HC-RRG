import Transition.GeometryVacancyFineRateBounds
import Transition.GeometryVacancyFineRateLog
import Transition.GeometryVacancyAll
namespace Transition.Field.Fine.Rate
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {r a t u e c k ζ : ℝ}

theorem good_001 : Good 0.001 0.00001 0.241 0.75 1.337 := by
  unfold Good
  have h := log_1000
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  linarith only [h]

theorem good_08 : Good 0.08 0.154 0.241 0.20 5.1 := by
  unfold Good
  have h := log_08
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  linarith only [h]

theorem good_13 : Good 0.13 0.262 0.136 0.06 17 := by
  unfold Good
  have h := log_13
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  linarith only [h]

theorem good_16 : Good 0.16 0.327 0.061 0.018 56 := by
  unfold Good
  have h := log_16
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  linarith only [h]

theorem good_18 : Good 0.18 0.356 0.016 0.012 84 := by
  unfold Good
  have h := log_18
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  linarith only [h]

def Event (d n : ℕ) (G : Graph n) :=
  JointEvent 0.001 d n G ∧
  JointEvent 0.08 d n G ∧
  JointEvent 0.13 d n G ∧
  JointEvent 0.16 d n G ∧
  JointEvent 0.18 d n G

theorem event_whp (hd : 0 < d) : WithHighProbabilityDegree d (Event d) := by
  have h001 := joint_whp (by norm_num : (0:ℝ)<0.001) (by norm_num) hd
  have h08 := joint_whp (by norm_num : (0:ℝ)<0.08) (by norm_num) hd
  have h13 := joint_whp (by norm_num : (0:ℝ)<0.13) (by norm_num) hd
  have h16 := joint_whp (by norm_num : (0:ℝ)<0.16) (by norm_num) hd
  have h18 := joint_whp (by norm_num : (0:ℝ)<0.18) (by norm_num) hd
  exact Vacancy.joint_event h001 (Vacancy.joint_event h08
    (Vacancy.joint_event h13 (Vacancy.joint_event h16 h18)))

theorem upper (hd : 0 < d) (hs : Scale d s) (ht : 0 < t)
    (hj : Joint r d t 0 0) : t ≤ s+1/d := by
  have hf := joint_tangent hd hs ht
  unfold Joint at hj
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at hj
  by_contra! h
  have hh : s ≤ t := by linarith [one_div_pos.mpr (Nat.cast_pos.mpr hd : (0:ℝ)<d)]
  linarith only [h,hf,hj,mul_nonneg hs.1.le (sub_nonneg.mpr hh)]

end
end Transition.Field.Fine.Rate
#print axioms Transition.Field.Fine.Rate.event_whp
#print axioms Transition.Field.Fine.Rate.upper

