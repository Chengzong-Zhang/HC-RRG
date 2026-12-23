import Transition.RayleighTilt

namespace Transition
noncomputable section
open Classical P8Hardcore
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)

def clockScale (b : ℝ) : ℝ := (Fintype.card V:ℝ)*(1+Real.exp b)

def logInverseBirthGap (b : ℝ) : ℝ :=
  -Real.log (clockScale (V:=V) b * spectralGap
    (hardCore G (fun _ => Real.exp b)) (heatBath G (Real.exp b)))

theorem clockScale_pos (b : ℝ) : 0 < clockScale (V:=V) b := by
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)

theorem trial_eq_rayleigh (f : State G → ℝ) (h : ∃ x y, f x ≠ f y) (b : ℝ) :
    trial (stateSize G) f (gradientWeight G f) b =
      -Real.log (clockScale (V:=V) b * rayleigh G (Real.exp b) f) := by
  let z := Real.exp b
  let μ := hardCore G (fun _ => z)
  obtain ⟨x,y,hxy⟩ := h
  have hv := variance_pos_of_ne (hardCore_pos G _ (fun _ => Real.exp_pos b)) f hxy
  have hg := gradient_tilt_pos G f b ⟨x,y,hxy⟩
  have hp := partition_tilt_pos G b
  have he : clockScale (V:=V) b * rayleigh G z f =
      (z*tilt (stateSize G) (gradientWeight G f) b) /
        (tilt (stateSize G) (fun _ => 1) b * variance μ f) := by
    unfold rayleigh
    rw [dirichlet_heatBath G z (Real.exp_pos b),birth_tilt]
    have hc := (clockScale_pos (V:=V) b).ne'
    simp only [clockScale,z,μ] at hc ⊢
    field_simp [hc,hv.ne',hp.ne']
    ring
  change _ = -Real.log (clockScale (V:=V) b * rayleigh G z f)
  rw [he,Real.log_div (mul_ne_zero (Real.exp_ne_zero b) hg.ne')
      (mul_ne_zero hp.ne' hv.ne'), Real.log_mul (Real.exp_ne_zero b) hg.ne']
  change Real.log (spread (stateSize G) f b) -
    (b+Real.log (tilt (stateSize G) (gradientWeight G f) b)) = _
  simp only [spread_variance,z,Real.log_exp,μ]
  ring

theorem active_of_rayleigh (f : State G → ℝ) (b : ℝ) (hf : ∃ x y, f x ≠ f y)
    (he : spectralGap (hardCore G (fun _ => Real.exp b)) (heatBath G (Real.exp b)) =
      rayleigh G (Real.exp b) f) :
    Active (stateSize G) (logInverseBirthGap G) b f (gradientWeight G f) := by
  have hV (t : ℝ) : 0 < variance (hardCore G (fun _ => Real.exp t)) f := by
    obtain ⟨x,y,hxy⟩ := hf
    exact variance_pos_of_ne (hardCore_pos G _ (fun _ => Real.exp_pos t)) f hxy
  refine ⟨gradientWeight_nonneg G f, fun t => ?_, fun t => gradient_tilt_pos G f t hf,
    ?_, fun t => ?_⟩
  · rw [spread_variance]
    exact mul_pos (partition_tilt_pos G t) (hV t)
  · rw [trial_eq_rayleigh G f hf,logInverseBirthGap,he]
  · rw [trial_eq_rayleigh G f hf,logInverseBirthGap]
    have hP := gap_positive_general G (Real.exp_pos t)
    have hh : spectralGap (hardCore G (fun _ => Real.exp t)) (heatBath G (Real.exp t)) ≤
        rayleigh G (Real.exp t) f := by
      obtain ⟨hp,hk,_,hs⟩ := thermal G (Real.exp_pos t)
      exact csInf_le ⟨0,fun r ⟨g,hg,he⟩ => he ▸ div_nonneg (energy_nonneg hp hk hs g) hg.le⟩
        ⟨f,hV t,rfl⟩
    exact neg_le_neg (Real.log_le_log (mul_pos (clockScale_pos t) hP)
      (mul_le_mul_of_nonneg_left hh (clockScale_pos (V:=V) t).le))

theorem logInverseBirthGap_active (b : ℝ) :
    ∃ f e, Active (stateSize G) (logInverseBirthGap G) b f e := by
  obtain ⟨f,_,hV,he,_⟩ := rayleigh_attained G (Real.exp_pos b)
  have hn : ∃ x y, f x ≠ f y := by
    by_contra! h
    let μ := hardCore G (fun _ => Real.exp b)
    have he' : f = fun _ => f (emptyState G) := funext fun x => h x _
    have hm (a : ℝ) : mean μ (fun _ => a) = a := by
      simp only [mean,← Finset.sum_mul,hardCore_sum G _ (fun _ => Real.exp_nonneg b),one_mul,μ]
    have hconst (a : ℝ) : variance μ (fun _ => a) = 0 := by
      have h := hm a
      change (∑ x, μ x*a) = a at h
      simp only [variance,mean,h,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
        mul_zero,Finset.sum_const_zero]
    apply hV.ne'
    rw [he']
    exact hconst _
  exact ⟨f,gradientWeight G f,active_of_rayleigh G f b hn he⟩

theorem stateSize_bound (x : State G) :
    0 ≤ stateSize G x ∧ stateSize G x ≤ Fintype.card V :=
  ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩

theorem logInverseBirthGap_lipschitz :
    LipschitzWith ⟨2*(Fintype.card V:ℝ)+1,by positivity⟩ (logInverseBirthGap G) :=
  envelope_lip (Nat.cast_nonneg _) (stateSize_bound G) (partition_tilt_pos G)
    (logInverseBirthGap_active G)

theorem logInverseBirthGap_ae :
    ∀ᵐ b : ℝ, ∀ f, (∃ x y, f x ≠ f y) →
      spectralGap (hardCore G (fun _ => Real.exp b)) (heatBath G (Real.exp b)) =
        rayleigh G (Real.exp b) f →
      mean (hardCore G (fun _ => Real.exp b)) f = 0 →
      deriv (logInverseBirthGap G) b =
        occ (stateSize G) (fun x => (f x)^2) b -
          occ (stateSize G) (gradientWeight G f) b - 1 := by
  filter_upwards [envelope_ae (Nat.cast_nonneg _) (stateSize_bound G)
    (partition_tilt_pos G) (logInverseBirthGap_active G)] with b hb f hne he hm
  apply hb f (gradientWeight G f) (active_of_rayleigh G f b hne he)
  rw [mean_tilt] at hm
  exact (div_eq_zero_iff.mp hm).resolve_right (partition_tilt_pos G b).ne'

end
end Transition
