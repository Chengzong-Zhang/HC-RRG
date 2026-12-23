import Transition.SmallActivityBalance
namespace Transition.Herbst
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (f : State G → ℝ)

def changeSq (X : State G) (i : V) := deathAt G f i X + (birthGradient G f i X)^2

def Lipschitz (K : ℝ) := ∀ X, ∑ i, changeSq G f X i ≤ K

theorem exp_point_aux {x y : ℝ} (h : x ≤ y) :
    (exp (y/2)-exp (x/2))^2 ≤ (y-x)^2*(exp x+exp y) := by
  have h1 := add_one_le_exp (x/2-y/2)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h1
  have h2 : exp (y/2)-exp (x/2) ≤ (y-x)*exp (y/2) := by
    linarith only [h1,mul_le_mul_of_nonneg_right h (exp_pos (y/2)).le]
  have hp : 0 ≤ exp (y/2)-exp (x/2) := sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
  refine (pow_le_pow_left₀ hp h2 2).trans ?_
  rw [mul_pow,sq (exp _),← exp_add,show y/2+y/2=y by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (sq_nonneg _)

theorem exp_point (t x y : ℝ) :
    (exp (t*y/2)-exp (t*x/2))^2 ≤ t^2 * ((y-x)^2 * (exp (t*x)+exp (t*y))) := by
  rw [← mul_assoc,← mul_pow,mul_sub]
  rcases le_total (t*x) (t*y) with h|h
  · exact exp_point_aux h
  rw [sub_sq_comm,sub_sq_comm (t*y),add_comm]
  exact exp_point_aux h

theorem endpoint_db (hu : ∀ i, 0 < u i) (i : V) (t : ℝ) :
    mean (hardCore G u) (fun X => deathAt G f i X * exp (t*f X)) =
    mean (hardCore G u) (fun X => if hi : Available G X i then
      u i * ((f (insertState G X i hi)-f X)^2 * exp (t*f (insertState G X i hi))) else 0) := by
  apply mul_left_cancel₀ (partition_pos G u (fun i => (hu i).le)).ne'
  rw [← raw_eq G u hu,← raw_eq G u hu]
  have he := Spread.raw_balance G u i (fun X => deathAt G f i X * exp (t*f X))
    (fun X => deathAt G f i X * exp (t*f X))
    (fun X h => by simp [deathAt,eraseState_of_absent G i X h]) (fun X _ => rfl)
  simpa only [deathAt,eraseState_insert] using he

theorem exp_site (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) (i : V) (t : ℝ) :
    mean (hardCore G u) (fun X => u i*(birthGradient G (fun Y => exp (t*f Y/2)) i X)^2) ≤
      2*t^2 * mean (hardCore G u) (fun X => changeSq G f X i * exp (t*f X)) := by
  have he : mean (hardCore G u) (fun X => changeSq G f X i * exp (t*f X)) =
      mean (hardCore G u) (fun X => deathAt G f i X * exp (t*f X)) +
      mean (hardCore G u) (fun X => (birthGradient G f i X)^2 * exp (t*f X)) := by
    simp only [mean,changeSq,add_mul,mul_add,sum_add_distrib]
  rw [he,endpoint_db G u f hu]
  unfold mean
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun X _ => ?_
  dsimp only
  rw [← mul_add,mul_left_comm (2*t^2)]
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  by_cases hi : Available G X i
  · simp only [birthGradient,dif_pos hi]
    let y := f (insertState G X i hi)
    let x := f X
    have hx := mul_le_mul_of_nonneg_left (exp_point t x y) (hu i).le
    have hh := mul_le_mul_of_nonneg_right (show u i ≤ 2 by linarith [hu' i])
      (mul_nonneg (sq_nonneg t) (mul_nonneg (sq_nonneg (y-x)) (exp_pos (t*x)).le))
    have hy := mul_nonneg (hu i).le
      (mul_nonneg (sq_nonneg t) (mul_nonneg (sq_nonneg (y-x)) (exp_pos (t*y)).le))
    unfold x y at *
    linarith only [hx,hh,hy]
  simp [birthGradient,hi]

theorem exp_energy (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) {K : ℝ}
    (hf : Lipschitz G f K) (t : ℝ) :
    birthEnergy G u (fun X => exp (t*f X/2)) ≤
      2*t^2*(K*mean (hardCore G u) (fun X => exp (t*f X))) := by
  rw [← E_gradient]
  refine (sum_le_sum (s:=univ) fun i _ => exp_site G u f hu hu' i t).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2*t^2)
  unfold mean
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,← sum_mul,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf X) (exp_pos _).le)
    (hardCore_pos G u hu X).le
end
end Transition.Herbst
#print axioms Transition.Herbst.exp_energy