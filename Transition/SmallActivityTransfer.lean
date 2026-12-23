import Transition.SmallActivityPin
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G) (u : Fin n → ℝ)

theorem partition_fin :
    (∑ Y : State G, weight G u Y) = partition G u := by
  exact congrArg (fun S : Fintype (State G) => @Finset.sum _ ℝ _ (@Finset.univ _ S) (weight G u))
    (Small.stateFintype_eq G)

theorem restricted_nonneg (hu : ∀ i, 0 ≤ u i) (i) : 0 ≤ restricted G B X u i := by
  unfold restricted
  split
  · exact hu i
  · rfl

theorem fiber_mean (μ f : State G → ℝ) :
    mean (fiberK G μ B X) f = (∑ Y ∈ extFiber G B X, μ Y * f Y) / ∑ Y ∈ extFiber G B X, μ Y := by
  unfold mean fiberK
  simp only [ite_mul,zero_mul,div_mul_eq_mul_div,← sum_filter,filter_univ_mem,sum_div]

theorem mean_restricted (hu : ∀ i, 0 < u i) (f g : State G → ℝ)
    (hg : ∀ Y ∈ extFiber G B X, f Y = g (freePart G B Y)) :
    mean (fiberK G (hardCore G u) B X) f = mean (hardCore G (restricted G B X u)) g := by
  have hm : 0 < weight G u (fixedPart G B X) := prod_pos fun i _ => hu i
  have hp : 0 < partition G u := partition_pos G u (fun i => (hu i).le)
  have he := sum_restricted G B X u (fun _ => 1)
  simp only [mul_one,partition_fin] at he
  have hfg := sum_congr (s₁:=extFiber G B X) rfl fun Y hY => congrArg (weight G u Y * ·) (hg Y hY)
  rw [fiber_mean]
  simp only [hardCore,mean,div_mul_eq_mul_div,← sum_div]
  rw [div_div_div_cancel_right₀ hp.ne',hfg,sum_restricted,he,mul_div_mul_left _ _ hm.ne']

theorem variance_restricted (hu : ∀ i, 0 < u i) (f g : State G → ℝ)
    (hg : ∀ Y ∈ extFiber G B X, f Y = g (freePart G B Y)) :
    variance (fiberK G (hardCore G u) B X) f =
      variance (hardCore G (restricted G B X u)) g := by
  rw [variance,variance,mean_restricted G B X u hu f g hg]
  apply mean_restricted G B X u hu
  exact fun Y hY => by rw [hg Y hY]

end
end Transition.Local
#print axioms Transition.Local.variance_restricted
