import Transition.BarrierIntegrate
import Transition.RayleighWitness
import Transition.SmallActivityBridge

namespace Transition
noncomputable section
open Classical P8Hardcore Real Filter MeasureTheory
open scoped Topology

attribute [local instance high] Small.stateFintype

variable {n d : ℕ} [Nonempty (Fin n)] {G : Graph n} {s b B δ : ℝ}

def occupationControl (G : Graph n) (d : ℕ) (s B b δ : ℝ) : Prop :=
  ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 b →
    clockScale (V := Fin n) t * gap G (exp t) < (n:ℝ)⁻¹ →
    ∀ f : State G → ℝ, mean (law G (exp t)) f = 0 → normSq (law G (exp t)) f = 1 →
    (∀ x, step (heatBath G (exp t)) f x = (1-gap G (exp t))*f x) →
    let p := normalizedTilt (stateSize G) (fun x => (f x)^2) t
    let q := normalizedTilt (stateSize G) (gradientWeight G f) t
    B < t+δ ∧ mean p (stateSize G) - mean q (stateSize G) ≤
      N n d * (integralWidth d s (t+δ) + 3*δ)

theorem inverse_log_identity (G : Graph n) (t : ℝ) :
    logInverseBirthGap G t = -(Real.log (clockScale (V := Fin n) t) + Real.log (gap G (exp t))) := by
  have h : 0 < gap G (exp t) := by
    rw [Small.gap_bridge]
    exact gap_positive_general G (exp_pos t)
  rw [Small.gap_bridge] at h ⊢
  exact congrArg Neg.neg (Real.log_mul (clockScale_pos (V := Fin n) t).ne' h.ne')

theorem tiny_gap (G : Graph n) {t : ℝ}
    (ht : Real.log n < logInverseBirthGap G t) :
    clockScale (V := Fin n) t * gap G (exp t) < (n:ℝ)⁻¹ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast ((Fin.pos_iff_nonempty (n := n)).mpr inferInstance)
  have hg : 0 < gap G (exp t) := by
    rw [Small.gap_bridge]
    exact gap_positive_general G (exp_pos t)
  rw [← Real.log_lt_log_iff (mul_pos (clockScale_pos _) hg) (by positivity),
    Real.log_inv,Real.log_mul (clockScale_pos _).ne' hg.ne']
  rw [inverse_log_identity] at ht
  linarith

theorem derivative_control (he : occupationControl G d s B b δ) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 b → Real.log n < logInverseBirthGap G t →
    B < t+δ ∧ deriv (logInverseBirthGap G) t ≤
      N n d*(integralWidth d s (t+δ)+3*δ) := by
  filter_upwards [he,logInverseBirthGap_ae G] with t ht ha hu hg
  obtain ⟨f,hm,hn,hdir,hf⟩ := normalized_gap_eigenfunction G (exp_pos t)
  have hE := ht hu (tiny_gap G hg) f hm hn
  rw [Small.gap_bridge] at hE
  obtain ⟨ht',hh⟩ := hE hf
  have hv : variance (hardCore G (fun _ => Real.exp t)) f = 1 := by
    simpa only [variance,hm,sub_zero,normSq] using hn
  have hf' : ∃ x y, f x ≠ f y := by
    by_contra! h
    have h0 : f = fun _ => f (emptyState G) := funext fun x => h x _
    have hm' : mean (hardCore G (fun _ => Real.exp t)) (fun _ => f (emptyState G)) = f (emptyState G) := by
      simp only [mean,← Finset.sum_mul,hardCore_sum G _ (fun _ => Real.exp_nonneg t),one_mul]
    have hz : f (emptyState G) = 0 := hm'.symm.trans (h0 ▸ hm)
    have hz' : f = 0 := h0.trans (funext fun _ => hz)
    simp [hz',variance,mean] at hv
  have hr : spectralGap (hardCore G (fun _ => Real.exp t)) (heatBath G (Real.exp t)) =
      rayleigh G (Real.exp t) f := by rw [rayleigh,hdir,hv,div_one]
  rw [ha f hf' hr hm]
  rw [normalizedTilt_mean,normalizedTilt_mean] at hh
  exact ⟨ht',by linarith only [hh]⟩

theorem gap_barrier_bound (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ B) (hb : 0 ≤ b) (ht : b+δ ≤ 0.1)
    (ha : logInverseBirthGap G 0 ≤ Real.log n)
    (he : occupationControl G d s B b δ) :
    Real.log (1/gap G (exp b)) / N n d ≤
      barrier d s (b+δ) + 3*δ*max (b-B+δ) 0 +
        (2*Real.log n + Real.log (1+exp b)) / N n d := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast ((Fin.pos_iff_nonempty (n := n)).mpr inferInstance)
  have hp : 0 < N n d := by unfold N; positivity
  have hi := integrate_active hd hl hs hδ hδ' hb ht hp.le
    (logInverseBirthGap_lipschitz G) ha (derivative_control he)
  have hw := (sub_le_sub_left (le_max_left (logInverseBirthGap G b) (Real.log n)) (Real.log n))
  have hg := inverse_log_identity G b
  rw [clockScale,Fintype.card_fin,Real.log_mul hn.ne' (by positivity)] at hg
  rw [one_div,Real.log_inv,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hi,hw,hg]

end
end Transition
#print axioms Transition.gap_barrier_bound
