import Transition.UpperGap
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Transition
noncomputable section
open Classical P8Hardcore

variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)

theorem affine_variance {S : Type} [Fintype S] (μ f : S → ℝ)
    (hμ : ∑ x, μ x = 1) (a t : ℝ) :
    variance μ (fun x => t * (f x - a)) = t^2 * variance μ f := by
  have hm : mean μ (fun x => t * (f x-a)) = t * (mean μ f-a) := by
    unfold mean
    simp only [mul_left_comm (μ _), ← Finset.mul_sum, mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hμ,one_mul]
  rw [variance,hm,variance]
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem affine_birth (u : V → ℝ) (f : State G → ℝ) (a t : ℝ) :
    birthEnergy G u (fun x => t * (f x-a)) = t^2 * birthEnergy G u f := by
  unfold birthEnergy
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro v _
  split <;> ring

theorem continuous_variance_fixed {S : Type} [Fintype S] (μ : S → ℝ) :
    Continuous (variance μ) := by
  unfold variance mean
  fun_prop

theorem continuous_birth_fixed (u : V → ℝ) : Continuous (birthEnergy G u) := by
  unfold birthEnergy
  refine continuous_finset_sum _ fun X _ => continuous_const.mul ?_
  refine continuous_finset_sum _ fun v _ => ?_
  by_cases h : Available G X v
  · simp only [dif_pos h]
    fun_prop
  · simp only [dif_neg h]
    exact continuous_const

def rayleighSphere : Set (State G → ℝ) :=
  Metric.sphere 0 1 ∩ {f | f (emptyState G) = 0}

theorem rayleigh_compact : IsCompact (rayleighSphere G) := by
  unfold rayleighSphere
  exact (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply _) continuous_const)

theorem rayleigh_variance_pos {z : ℝ} (hz : 0 < z) {f : State G → ℝ}
    (hf : f ∈ rayleighSphere G) : 0 < variance (hardCore G (fun _ => z)) f := by
  have hn : ‖f‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hf.1
  have h₀ : f (emptyState G) = 0 := hf.2
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    have he : f = 0 := funext h
    simp [he] at hn
  exact variance_pos_of_ne (hardCore_pos G _ (fun _ => hz)) f (x:=x)
    (y:=emptyState G) (h₀ ▸ hx)

theorem rayleigh_normalization {z : ℝ} (hz : 0 < z) (f : State G → ℝ)
    (hf : 0 < variance (hardCore G (fun _ => z)) f) :
    ∃ g ∈ rayleighSphere G, ∀ t > (0:ℝ),
      dirichlet (hardCore G (fun _ => t)) (heatBath G t) g /
        variance (hardCore G (fun _ => t)) g =
      dirichlet (hardCore G (fun _ => t)) (heatBath G t) f /
        variance (hardCore G (fun _ => t)) f := by
  let w (x : State G) := f x - f (emptyState G)
  have hw : w ≠ 0 := by
    intro h
    have h' := affine_variance (hardCore G (fun _ => z)) f
      (hardCore_sum G _ (fun _ => hz.le)) (f (emptyState G)) 1
    have he : (fun x => (1:ℝ)*(f x-f (emptyState G))) = w := by
      funext x
      exact one_mul _
    rw [he,h] at h'
    simp [variance,mean] at h'
    unfold variance mean at hf
    linarith only [h',hf]
  let g : State G → ℝ := ‖w‖⁻¹ • w
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨g, ⟨?_,?_⟩,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  · change ‖w‖⁻¹ * (f (emptyState G)-f (emptyState G)) = 0
    rw [sub_self,mul_zero]
  · intro t ht
    rw [dirichlet_heatBath G t ht,dirichlet_heatBath G t ht]
    change birthEnergy G (fun _ => t) (fun x => ‖w‖⁻¹*(f x-f (emptyState G))) / _ /
      variance (hardCore G (fun _ => t)) (fun x => ‖w‖⁻¹*(f x-f (emptyState G))) = _
    rw [affine_birth,affine_variance _ _ (hardCore_sum G _ (fun _ => ht.le))]
    rw [mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hn.ne'))]

end
end Transition
