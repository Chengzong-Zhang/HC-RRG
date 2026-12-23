import Transition.SmallActivityAngularIMS
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

theorem dir_norm (hu : ∀ i, 0 < u i) (X : State G) :
    rad G u g X * (∑ i, (dir G u g i X)^2) = rad G u g X := by
  by_cases hr : rad G u g X = 0
  · rw [hr,zero_mul]
  simp only [dir,div_pow,← sum_div,← Q_eq G u g hu]
  rw [← rad_sq G u g hu,div_self (pow_ne_zero _ hr),mul_one]

theorem scale_metric (hu : ∀ i, 0 < u i) (X Y : State G) (a b : ℝ) :
    (∑ i, (a * weightedField G u g i X - b * weightedField G u g i Y)^2) =
    (a * rad G u g X - b * rad G u g Y)^2 +
      (a * rad G u g X)*(b * rad G u g Y) *
        ∑ i, (dir G u g i X - dir G u g i Y)^2 := by
  have he (i) : 2*(a*weightedField G u g i X)*(b*weightedField G u g i Y) =
      (a*rad G u g X)*(b*rad G u g Y)*(2*dir G u g i X*dir G u g i Y) := by
    rw [← factor G u g hu X,← factor G u g hu Y]
    ring
  simp only [sub_sq,he,mul_pow,sum_add_distrib,sum_sub_distrib,← mul_sum,← Q_eq G u g hu,
    ← rad_sq G u g hu]
  linarith only [congrArg ((a*b*rad G u g Y) * ·) (dir_norm G u g hu X),
    congrArg ((a*b*rad G u g X) * ·) (dir_norm G u g hu Y)]

theorem radial_identity (hu : ∀ i, 0 < u i) :
    birthEnergy G u (rad G u g) + I G u g =
      ∑ i, birthEnergy G u (weightedField G u g i) := by
  rw [I_eq,mean_idx]
  unfold birthEnergy mean
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_sum,← mul_add,← sum_add_distrib,sum_comm (s:=univ) (t:=univ)]
  apply congrArg (hardCore G u X * ·)
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Available G X j
  · simp only [dif_pos hj,← mul_sum]
    have h := scale_metric G u g hu X (insertState G X j hj) 1 1
    simp only [one_mul] at h
    simp_rw [show ∀ i, (weightedField G u g i (insertState G X j hj)-weightedField G u g i X)^2 =
      (weightedField G u g i X-weightedField G u g i (insertState G X j hj))^2 from
      fun i => (sub_sq_comm _ _)]
    rw [h,sub_sq_comm (rad G u g (insertState G X j hj))]
    ring
  simp [hj]

theorem radial_bound {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hg : Legal G g) :
    birthEnergy G u (rad G u g) + I G u g ≤
      H G u g + 1.05*((d:ℝ)+1)*E G u g := by
  rw [radial_identity G u g hu]
  exact field_charge G u g hd hu hu' hg
end
end Transition.Angle
#print axioms Transition.Angle.radial_bound
