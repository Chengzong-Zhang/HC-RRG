import Transition.SmallActivityBridgeGap
namespace Transition.LowGradient
noncomputable section
open Classical Real P8Hardcore Local Finset
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

theorem lap_eq (hu : ∀ i, 0 < u i) (f : State G → ℝ) : lap G u f = negativeGenerator G u f := by
  funext X
  rw [negativeGenerator_rates G u hu]
  unfold lap divField
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ X.val
  · simp [siteRate,hj]
  by_cases h : Available G X j
  · simp only [siteRate,hj,if_false,birthGradient,dif_pos h]
    ring
  simp [siteRate,hj,birthGradient,h]

theorem polar_expansion (χ : State G → ℝ) (g : Local.Field G) :
    let k := times G (fun X => (χ X)^2) g
    K G u (fun i X => k i X+g i X) =
      K G u k+2*fieldSum G u (polar G u g k)+K G u g := by
  intro k
  unfold K fieldSum
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  by_cases he : i = j
  · subst j
    simp only [polar,ite_true]
    ring
  by_cases ha : G.Adj i j
  · simp only [polar,if_neg he,if_pos ha,k,times]
    ring
  simp only [polar,if_neg he,if_neg ha,birthGradient]
  split <;> ring

theorem eigen_local (hu : ∀ i, 0 < u i) (χ f : State G → ℝ) {γ : ℝ}
    (he : ∀ X, negativeGenerator G u f X = γ*f X) :
    let g := birthGradient G f
    fieldSum G u (polar G u g (times G (fun X => (χ X)^2) g)) =
      γ*E G u (times G χ g) := by
  intro g
  let k := times G (fun X => (χ X)^2) g
  have hk : Legal G k := fun i X hi => by simp [k,times,g,birthGradient,hi]
  have h := K_vary G u hu (liftField G k) f 1
  rw [coord_vary,recover G hk] at h
  simp only [one_mul,one_pow,mul_one] at h
  change K G u (fun i X => k i X+g i X) = K G u k+2*mean (hardCore G u)
    (fun X => divField G u (liftField G k) X*lap G u f X)+normSq (hardCore G u) (lap G u f) at h
  have hv : mean (hardCore G u) (fun X => divField G u (liftField G k) X*lap G u f X) =
      γ * E G u (times G χ g) := by
    calc
      _ = γ*mean (hardCore G u) (fun X => f X * divField G u (liftField G k) X) := by
        simp only [lap_eq G u hu,mean,mul_sum,he]
        exact sum_congr rfl (fun X _ => by ring)
      _ = _ := by
        rw [dual G u hu,recover G hk]
        apply congrArg (γ * ·)
        unfold E
        exact sum_congr rfl fun i _ => sum_congr rfl fun X _ => by dsimp [k,times,g]; ring
  rw [hv,← Bridge.K_gradient G u hu] at h
  have hp := polar_expansion G u χ g
  change K G u (fun i X => k i X+g i X) = K G u k+2*fieldSum G u (polar G u g k)+K G u g at hp
  change fieldSum G u (polar G u g k) = _
  change K G u (fun i X => k i X+g i X) = K G u k+2*(γ * E G u (times G χ g))+K G u g at h
  linarith only [h,hp]

end
end Transition.LowGradient
#print axioms Transition.LowGradient.eigen_local
