import Transition.RayleighEigen
import Transition.RayleighEnvelope

namespace Transition
noncomputable section
open Classical P8Hardcore Filter
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)

theorem gap_poincare_all {z : ℝ} (hz : 0 < z) (f : State G → ℝ) :
    spectralGap (hardCore G (fun _ => z)) (heatBath G z) *
      variance (hardCore G (fun _ => z)) f ≤
        dirichlet (hardCore G (fun _ => z)) (heatBath G z) f := by
  obtain ⟨hp,hk,_,hs⟩ := thermal G hz
  by_cases h : 0 < variance (hardCore G (fun _ => z)) f
  · apply (le_div_iff₀ h).mp
    apply csInf_le
    · refine ⟨(0:ℝ),?_⟩
      intro q hq
      obtain ⟨g,hg,he⟩ := hq
      rw [he]
      exact div_nonneg (energy_nonneg hp hk hs g) hg.le
    · exact ⟨f,h,rfl⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (gap_positive_general G hz).le
      (le_of_not_gt h)).trans (energy_nonneg hp hk hs f)

theorem normalized_gap_eigenfunction {z : ℝ} (hz : 0 < z) :
    ∃ f : State G → ℝ, mean (hardCore G (fun _ => z)) f = 0 ∧
      normSq (hardCore G (fun _ => z)) f = 1 ∧
      dirichlet (hardCore G (fun _ => z)) (heatBath G z) f =
        spectralGap (hardCore G (fun _ => z)) (heatBath G z) ∧
      ∀ x, step (heatBath G z) f x =
        (1-spectralGap (hardCore G (fun _ => z)) (heatBath G z))*f x := by
  let μ := hardCore G (fun _ => z)
  let P := heatBath G z
  let γ := spectralGap μ P
  obtain ⟨g,_,hg,hmin,_⟩ := rayleigh_attained G hz
  change 0 < variance μ g at hg
  have he : γ * variance μ g = dirichlet μ P g := (eq_div_iff hg.ne').mp hmin
  obtain ⟨hμ,hP,hrev,_⟩ := thermal G hz
  let t := (Real.sqrt (variance μ g))⁻¹
  let f := fun x => t * centeredAt μ g x
  have hmean : mean μ f = 0 := by
    have h := mean_centered μ g hμ
    simp only [f,mean,mul_left_comm (μ _),← Finset.mul_sum]
    change t*mean μ (centeredAt μ g) = 0
    rw [h,mul_zero]
  have ht : t^2 * variance μ g = 1 := by
    dsimp [t]
    rw [inv_pow,Real.sq_sqrt hg.le,inv_mul_cancel₀ hg.ne']
  have hn : variance μ f = 1 := (affine_variance μ g hμ.2 _ t).trans ht
  have hd : dirichlet μ P f = γ := by
    have hd : dirichlet μ P f = t^2 * dirichlet μ P g := by
      simp only [μ,P,dirichlet_heatBath G z hz,f,centeredAt,affine_birth,mul_div_assoc]
    rw [hd,← he,mul_left_comm,ht,mul_one]
  have hn' : normSq μ f = 1 := by simpa only [variance,hmean,sub_zero,normSq] using hn
  refine ⟨f,hmean,hn',hd,?_⟩
  exact minimizer_eigen (hardCore_pos G _ (fun _ => hz)) hμ hrev
    (gap_poincare_all G hz) hmean (by rw [hn,mul_one,hd])

def normalizedTilt {S : Type} (m w : S → ℝ) [Fintype S] (b : ℝ) (x : S) :=
  Real.exp (b*m x)*w x / tilt m w b

theorem normalizedTilt_probability {S : Type} [Fintype S] (m w : S → ℝ)
    (b : ℝ) (h : ∀ x, 0 ≤ w x) (hpos : 0 < tilt m w b) :
    IsProbability (normalizedTilt m w b) := by
  refine ⟨fun x => div_nonneg (mul_nonneg (Real.exp_nonneg _) (h x)) hpos.le,?_⟩
  rw [show (∑ x, normalizedTilt m w b x) = tilt m w b / tilt m w b by
    simp only [normalizedTilt,← Finset.sum_div,tilt]]
  exact div_self hpos.ne'

theorem normalizedTilt_mean {S : Type} [Fintype S] (m w : S → ℝ) (b : ℝ) :
    mean (normalizedTilt m w b) m = occ m w b := by
  simp only [mean,normalizedTilt,div_mul_eq_mul_div,← Finset.sum_div,occ]

theorem logInverseBirthGap_ae_probabilities :
    ∀ᵐ b : ℝ, ∃ f : State G → ℝ,
      mean (hardCore G (fun _ => Real.exp b)) f = 0 ∧
      normSq (hardCore G (fun _ => Real.exp b)) f = 1 ∧
      let p := normalizedTilt (stateSize G) (fun x => (f x)^2) b
      let q := normalizedTilt (stateSize G) (gradientWeight G f) b
      IsProbability p ∧ IsProbability q ∧
      deriv (logInverseBirthGap G) b = mean p (stateSize G) - mean q (stateSize G) - 1 := by
  filter_upwards [logInverseBirthGap_ae G] with b hb
  obtain ⟨f,hmean,hnorm,hdir,_⟩ := normalized_gap_eigenfunction G (Real.exp_pos b)
  have hv : variance (hardCore G (fun _ => Real.exp b)) f = 1 := by
    simpa only [variance,hmean,sub_zero, normSq] using hnorm
  have hn : ∃ x y, f x ≠ f y := by
    by_contra! h
    have he : f = fun _ => f (emptyState G) := funext fun x => h x _
    have hm' : mean (hardCore G (fun _ => Real.exp b)) (fun _ => f (emptyState G)) = f (emptyState G) := by
      simp only [mean,← Finset.sum_mul,hardCore_sum G _ (fun _ => Real.exp_nonneg b),one_mul]
    have hzero : f (emptyState G) = 0 := hm'.symm.trans (he ▸ hmean)
    have hf : f = 0 := he.trans (funext fun _ => hzero)
    simp [hf,variance,mean] at hv
  have hmin : spectralGap (hardCore G (fun _ => Real.exp b)) (heatBath G (Real.exp b)) =
      rayleigh G (Real.exp b) f := by rw [rayleigh,hdir,hv,div_one]
  have hpos : 0 < tilt (stateSize G) (fun x => (f x)^2) b := by
    have h := spread_variance G f b
    rw [hv,mul_one] at h
    refine (partition_tilt_pos G b).trans_le ?_
    rw [← h,spread]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (partition_tilt_pos G b).le)
  refine ⟨f,hmean,hnorm,normalizedTilt_probability _ _ _ (fun _ => sq_nonneg _) hpos,
    normalizedTilt_probability _ _ _ (gradientWeight_nonneg G f) (gradient_tilt_pos G f b hn),?_⟩
  rw [normalizedTilt_mean,normalizedTilt_mean]
  exact hb f hn hmin hmean

end
end Transition
