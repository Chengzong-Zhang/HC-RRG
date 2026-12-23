import Transition.SmallActivityDual
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace Transition.Local
open P8Hardcore Finset Filter
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

def vary (F : Field G) (f : State G → ℝ) (t : ℝ) : Field G :=
  fun i X => F i X + t*f X

omit [Fintype V] in
theorem grad_affine (h f : State G → ℝ) (i : V) (X : State G) (t : ℝ) :
    birthGradient G (fun Y => h Y + t*f Y) i X =
      birthGradient G h i X + t * birthGradient G f i X := by
  by_cases hi : Available G X i <;> simp [birthGradient,hi] <;> ring

omit [Fintype V] in
theorem coord_vary (F : Field G) (f : State G → ℝ) (t : ℝ) :
    coord G (vary G F f t) = fun i X => coord G F i X + t*birthGradient G f i X := by
  funext i X
  exact grad_affine G (F i) f i X t

theorem div_vary (F : Field G) (f : State G → ℝ) (t : ℝ) :
    divField G u (vary G F f t) = fun X =>
      divField G u F X + t * divField G u (fun _ => f) X := by
  funext X
  unfold divField
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold siteRate vary
  by_cases hi : i ∈ X.val
  · rw [if_pos hi,if_pos hi,if_pos hi]
    ring
  rw [if_neg hi,if_neg hi,if_neg hi,grad_affine]
  ring

omit [Fintype V] in
theorem curl_vary (F : Field G) (f : State G → ℝ) (t : ℝ) :
    curlTerm G u (vary G F f t) = curlTerm G u F := by
  funext X i j
  by_cases h : i ≠ j ∧ ¬G.Adj i j
  · simp only [curlTerm,if_pos h,dif,coord_vary,grad_affine]
    rw [mixed_commute G f i j h.1 h.2 X]
    ring
  simp [curlTerm,h]

theorem E_vary (hu : ∀ i, 0 < u i) (F : Field G) (f : State G → ℝ) (t : ℝ) :
    E G u (coord G (vary G F f t)) = E G u (coord G F) +
    2*t*mean (hardCore G u) (fun X => f X * divField G u F X) + t^2 * birthEnergy G u f := by
  rw [coord_vary,dual G u hu,← E_gradient]
  simp only [E,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun X _ => by ring

theorem K_vary (hu : ∀ i, 0 < u i) (F : Field G) (f : State G → ℝ) (t : ℝ) :
    K G u (coord G (vary G F f t)) = K G u (coord G F) +
    2*t*mean (hardCore G u) (fun X => divField G u F X * divField G u (fun _ => f) X) +
    t^2 * normSq (hardCore G u) (divField G u (fun _ => f)) := by
  unfold K
  rw [coord_energy,coord_energy,hodge G u hu,hodge G u hu,curl_vary,div_vary]
  have h (X) : (divField G u F X + t * divField G u (fun _ => f) X)^2 =
      divField G u F X ^ 2 + 2*t*(divField G u F X * divField G u (fun _ => f) X) +
        t^2 * divField G u (fun _ => f) X ^ 2 := by ring
  simp only [normSq,mean,h,mul_add,sum_add_distrib,
    mul_left_comm (hardCore G u _) (2*t),mul_left_comm (hardCore G u _) (t^2),← mul_sum]
  ring

theorem variation_scalar (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ 2*a*t + b*t^2) : a = 0 := by
  have hmin : IsLocalMin (fun t => 2*a*t + b*t^2) 0 :=
    Eventually.of_forall fun t => by simpa using h t
  have hh := hmin.hasDerivAt_eq_zero (((hasDerivAt_id' (0:ℝ)).const_mul (2*a)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul b))
  norm_num at hh
  linarith

theorem gradient_equation (hu : ∀ i, 0 < u i) (F : Field G) (r : ℝ)
    (heq : K G u (coord G F) = r * E G u (coord G F))
    (hmin : ∀ k : Field G, Legal G k → r * E G u k ≤ K G u k) :
    birthEnergy G u (divField G u F) = r * normSq (hardCore G u) (divField G u F) := by
  let f := divField G u F
  apply sub_eq_zero.mp
  apply variation_scalar _ (normSq (hardCore G u) (divField G u (fun _ => f)) -
    r * birthEnergy G u f)
  intro t
  have h := hmin _ (legal_coord G (vary G F f t))
  rw [E_vary G u hu,K_vary G u hu,heq] at h
  have hh : mean (hardCore G u) (fun X => f X * divField G u F X) =
      normSq (hardCore G u) f := by simp only [f,normSq,pow_two]
  rw [hh] at h
  have he : mean (hardCore G u) (fun X => divField G u F X * divField G u (fun _ => f) X) =
      birthEnergy G u f := gradient_diag G u hu f
  rw [he] at h
  unfold f at *
  linarith only [h]

end
end Transition.Local
