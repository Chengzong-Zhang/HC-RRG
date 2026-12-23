import Transition.SmallActivityTransfer
import Transition.SmallActivitySingle
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G) (u : Fin n → ℝ)

theorem weighted_tilt (v b : Fin n → ℝ) (t a : ℝ) (f : State G → ℝ) :
    mean (hardCore G v) (fun Z => exp (t * (a + linear G b Z)) * f Z) =
      (exp (t*a) / partition G v) *
      ∑ Z, weight G (fun i => v i * exp (t*b i)) Z * f Z := by
  have he (Z : State G) :
      weight G (fun i => v i * exp (t*b i)) Z = weight G v Z * exp (t * linear G b Z) := by
    rw [linear,mul_sum,Real.exp_sum]
    exact prod_mul_distrib
  rw [mean,mul_sum]
  apply sum_congr rfl
  intro Z _
  rw [he,mul_add,exp_add,hardCore]
  ring

theorem transfer_tilt (hu : ∀ i, 0 < u i) {Y : State G → ℝ}
    {a : ℝ} {b : Fin n → ℝ} (h : ∀ Z ∈ extFiber G B X,
      Y Z = a + linear G b (freePart G B Z))
    (t : ℝ) (f g : State G → ℝ) (hg : ∀ Z ∈ extFiber G B X, f Z = g (freePart G B Z)) :
    mean (tiltedLaw (fiberK G (hardCore G u) B X) Y t) f =
      mean (hardCore G (fun i => restricted G B X u i * exp (t*b i))) g := by
  let v := restricted G B X u
  let μ := fiberK G (hardCore G u) B X
  have hm : 0 < exp (t*a) / partition G v :=
    div_pos (exp_pos _) (partition_pos G v (restricted_nonneg G B X u (fun i => (hu i).le)))
  have he : mean μ (fun Z => exp (t*Y Z) * f Z) =
      mean (hardCore G v) (fun Z => exp (t*(a + linear G b Z)) * g Z) := by
    apply mean_restricted G B X u hu
    intro Z hZ
    rw [h Z hZ,hg Z hZ]
  have hz : finiteMGF μ Y t =
      mean (hardCore G v) (fun Z => exp (t*(a + linear G b Z)) * 1) := by
    change mean μ (fun Z => exp (t*Y Z)) = _
    apply mean_restricted G B X u hu
    intro Z hZ
    rw [h Z hZ,mul_one]
  have hc : mean (tiltedLaw μ Y t) f =
      mean μ (fun Z => exp (t*Y Z) * f Z) / finiteMGF μ Y t := by
    simp only [mean,tiltedLaw,div_mul_eq_mul_div,← sum_div,mul_assoc]
  rw [hc,he,hz,weighted_tilt,weighted_tilt,mul_div_mul_left _ _ hm.ne']
  simp only [mul_one,partition_fin,mean,hardCore,div_mul_eq_mul_div,← sum_div]
  rfl

theorem variance_tilt (hu : ∀ i, 0 < u i) {Y : State G → ℝ}
    {a : ℝ} {b : Fin n → ℝ} (h : ∀ Z ∈ extFiber G B X,
      Y Z = a + linear G b (freePart G B Z))
    (t : ℝ) :
    variance (tiltedLaw (fiberK G (hardCore G u) B X) Y t) Y =
      variance (hardCore G (fun i => restricted G B X u i * exp (t*b i))) (linear G b) := by
  let v := fun i => restricted G B X u i * exp (t*b i)
  have hv (i) : 0 ≤ v i :=
    mul_nonneg (restricted_nonneg G B X u (fun k => (hu k).le) i) (exp_pos _).le
  have h1 : (∑ Z, hardCore G v Z) = 1 := by
    simp only [hardCore,← sum_div,partition_fin,div_self (partition_pos G v hv).ne']
  have he : mean (hardCore G v) (fun Z => a + linear G b Z) = a + mean (hardCore G v) (linear G b) := by
    simp only [mean,mul_add,sum_add_distrib,← sum_mul,h1,one_mul]
  rw [variance,variance,transfer_tilt G B X u hu h t Y (fun Z => a + linear G b Z) h,he]
  apply transfer_tilt G B X u hu h t
  intro Z hZ
  rw [h Z hZ,add_sub_add_left_eq_sub]

theorem single_fin (i j : Fin n) (ha : (puncture G i j).IsAcyclic)
    (hu : ∀ k, 0 ≤ u k) (hx : ∀ k, u k ≤ 2) (b : Fin n → ℝ) :
    variance (hardCore G u) (linear G b) ≤ 502 * ∑ k, (b k)^2 := by
  have e := congrArg (fun F => @variance _ F (hardCore G u) (linear G b)) (Small.stateFintype_eq G)
  refine e.trans_le ?_
  refine (single_variance G u i j ha hu hx b).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by norm_num : (0:ℝ) ≤ 502))
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [vacancy G u k hu])

end
end Transition.Local
#print axioms Transition.Local.variance_tilt
