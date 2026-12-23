import Transition.SmallActivityLSI
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/- Finite cumulant bounds adapted from P8Hardcore.Entropy,
   P8Hardcore.PairingChernoff and P8Hardcore.EntropyTilt. -/
namespace Transition.Local
open P8Hardcore Transition.Small
noncomputable section
open Classical
set_option maxHeartbeats 650000
section
variable {S : Type} [Fintype S]
/-- Finite entropy variational inequality used for exponential occupation
tilts. The density f is allowed to vanish on part of the state space. -/
theorem entropy_variational {μ : S → ℝ} (hμ : IsProbability μ)
    (f h : S → ℝ) (hf : ∀ x, 0 ≤ f x) (hm : mean μ f = 1) :
    mean μ (fun x => f x * h x) - Real.log (mean μ (fun x => Real.exp (h x))) ≤
      finiteEntropy μ f := by
  let Z := mean μ (fun x => Real.exp (h x))
  have hmass : ∃ x, 0 < μ x := by
    by_contra! hh
    have hzero (x : S) : μ x = 0 := le_antisymm (hh x) (hμ.1 x)
    have h := hμ.2
    simp [hzero] at h
  obtain ⟨x₀, hx₀⟩ := hmass
  have hz : 0 < Z :=
    (mul_pos hx₀ (Real.exp_pos _)).trans_le (Finset.single_le_sum
      (f := fun x => μ x * Real.exp (h x))
      (fun x _ => mul_nonneg (hμ.1 x) (Real.exp_nonneg _)) (Finset.mem_univ x₀))
  have hpoint (x : S) :
      f x * h x - Real.log Z * f x - mulLog (f x) ≤ Real.exp (h x) / Z - f x := by
    rcases (hf x).eq_or_lt with he | hp
    · rw [← he]
      simpa [mulLog] using div_nonneg (Real.exp_nonneg (h x)) hz.le
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (h x)) hz) hp)
      rw [Real.log_div (div_ne_zero (Real.exp_ne_zero _) hz.ne') hp.ne',
        Real.log_div (Real.exp_ne_zero _) hz.ne', Real.log_exp] at hlog
      have hl := mul_le_mul_of_nonneg_right hlog hp.le
      simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hl
      simp only [mulLog]
      nlinarith only [hl]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset S)) fun x _ =>
    mul_le_mul_of_nonneg_left (hpoint x) (hμ.1 x)
  have hzsum : ∑ x, μ x * (Real.exp (h x) / Z) = 1 := by
    simp only [← mul_div_assoc, ← Finset.sum_div]
    change Z / Z = 1
    exact div_self hz.ne'
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (μ _) (Real.log Z),
    ← Finset.mul_sum, show ∑ x, μ x * f x = 1 from hm, hzsum, mul_one, sub_self] at hs
  change mean μ (fun x => f x * h x) - Real.log Z ≤ _
  rw [finiteEntropy, hm, show mulLog 1 = 0 by simp [mulLog], sub_zero]
  simpa only [mean, Function.comp_apply] using (sub_nonpos.mp hs)


end
section
variable {A : Type} [Fintype A]
def finiteMGF (μ Y : A → ℝ) (a : ℝ) : ℝ := ∑ x, μ x * Real.exp (a * Y x)

theorem finiteMGF_derivative (μ Y : A → ℝ) (a : ℝ) :
    HasDerivAt (finiteMGF μ Y) (∑ x, μ x * (Y x * Real.exp (a * Y x))) a := by
  apply HasDerivAt.sum
  intro x _
  have h := (((hasDerivAt_id a).mul_const (Y x)).exp).const_mul (μ x)
  convert h using 1
  simp only [id_eq]
  ring


end
section FiniteLaw

variable {S : Type} [Fintype S]

def tiltedLaw (μ Y : S → ℝ) (t : ℝ) (x : S) : ℝ :=
  μ x * Real.exp (t * Y x) / finiteMGF μ Y t

theorem finiteMGF_pos_of_probability {μ : S → ℝ} (hμ : IsProbability μ)
    (Y : S → ℝ) (t : ℝ) : 0 < finiteMGF μ Y t := by
  have h : ∃ x, 0 < μ x := by
    by_contra! hn
    have hz (x : S) : μ x = 0 := le_antisymm (hn x) (hμ.1 x)
    have hm := hμ.2
    simp [hz] at hm
  obtain ⟨x, hx⟩ := h
  exact (mul_pos hx (Real.exp_pos _)).trans_le (Finset.single_le_sum
    (f := fun x => μ x * Real.exp (t * Y x)) (fun x _ => mul_nonneg (hμ.1 x) (Real.exp_nonneg _))
    (Finset.mem_univ x))

theorem tiltedLaw_probability {μ : S → ℝ} (hμ : IsProbability μ)
    (Y : S → ℝ) (t : ℝ) : IsProbability (tiltedLaw μ Y t) := by
  have h := finiteMGF_pos_of_probability hμ Y t
  refine ⟨fun x => div_nonneg (mul_nonneg (hμ.1 x) (Real.exp_nonneg _)) h.le, ?_⟩
  unfold tiltedLaw
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem tiltedLaw_zero {μ : S → ℝ} (hμ : IsProbability μ) (Y : S → ℝ) :
    tiltedLaw μ Y 0 = μ := by
  have h : finiteMGF μ Y 0 = 1 := by simp [finiteMGF, hμ.2]
  funext x
  simp [tiltedLaw, h]

theorem finiteLogMGF_derivative {μ : S → ℝ} (hμ : IsProbability μ)
    (Y : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (finiteMGF μ Y s)) (mean (tiltedLaw μ Y t) Y) t := by
  have ht := (finiteMGF_pos_of_probability hμ Y t).ne'
  convert (finiteMGF_derivative μ Y t).log ht using 1
  simp only [mean, tiltedLaw, ← Finset.sum_div, div_mul_eq_mul_div]
  apply congrArg (· / finiteMGF μ Y t)
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem variance_eq_mean_sq {μ : S → ℝ} (hμ : IsProbability μ) (Y : S → ℝ) :
    variance μ Y = mean μ (fun x => (Y x)^2) - (mean μ Y)^2 := by
  let m := mean μ Y
  change (∑ x, μ x * (Y x - m)^2) = _
  have h (x : S) : μ x * (Y x - m)^2 =
      μ x * (Y x)^2 - (2 * m) * (μ x * Y x) + m^2 * μ x := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ.2, mul_one]
  change (mean μ (fun x => (Y x)^2) - (2 * m) * m + m^2) = _
  ring

theorem tiltedMean_derivative {μ : S → ℝ} (hμ : IsProbability μ)
    (Y : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s => mean (tiltedLaw μ Y s) Y) (variance (tiltedLaw μ Y t) Y) t := by
  let Z := finiteMGF μ Y
  let N (s : ℝ) := ∑ x, μ x * (Y x * Real.exp (s * Y x))
  let B := ∑ x, μ x * ((Y x)^2 * Real.exp (t * Y x))
  have hz : 0 < Z t := finiteMGF_pos_of_probability hμ Y t
  have hN : HasDerivAt N B t := by
    apply HasDerivAt.sum
    intro x _
    have h := ((((hasDerivAt_id t).mul_const (Y x)).exp).const_mul (Y x)).const_mul (μ x)
    convert h using 1
    simp only [id_eq]
    ring
  have he (s : ℝ) : mean (tiltedLaw μ Y s) Y = N s / Z s := by
    unfold mean tiltedLaw
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have hB : mean (tiltedLaw μ Y t) (fun x => (Y x)^2) = B / Z t := by
    unfold mean tiltedLaw
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [he]
  convert hN.div (finiteMGF_derivative μ Y t) hz.ne' using 1
  rw [variance_eq_mean_sq (tiltedLaw_probability hμ Y t) Y, he, hB]
  change B / Z t - (N t / Z t)^2 = (B * Z t - N t * N t) / (Z t)^2
  field_simp
  ring

/-- A variance bound along a finite exponential tilt gives a quadratic
bound on the cumulant-generating function along that tilt. -/
theorem finiteLogMGF_le_of_tilted_variance {μ : S → ℝ} (hμ : IsProbability μ)
    (Y : S → ℝ) (A : ℝ) (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, variance (tiltedLaw μ Y t) Y ≤ 2 * A) :
    Real.log (finiteMGF μ Y 1) ≤ mean μ Y + A := by
  let F (t : ℝ) := Real.log (finiteMGF μ Y t)
  let m (t : ℝ) := mean (tiltedLaw μ Y t) Y
  let b (t : ℝ) := m t - 2 * A * t
  have hb (t : ℝ) : HasDerivAt b (variance (tiltedLaw μ Y t) Y - 2 * A) t := by
    simpa only [id_eq, mul_one] using
      (tiltedMean_derivative hμ Y t).sub ((hasDerivAt_id t).const_mul (2 * A))
  have hbD : Differentiable ℝ b := fun t => (hb t).differentiableAt
  have hbAnti : AntitoneOn b (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hbD.continuous.continuousOn hbD.differentiableOn
    intro t ht
    rw [(hb t).deriv]
    exact sub_nonpos.mpr (hA t (interior_subset ht))
  have hb0 : b 0 = mean μ Y := by simp [b, m, tiltedLaw_zero hμ]
  have hbnd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : m t ≤ mean μ Y + 2 * A * t := by
    have h := hbAnti (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) ht ht.1
    rw [hb0] at h
    exact sub_le_iff_le_add.mp h
  let R (t : ℝ) := F t - (mean μ Y * t + A * t^2)
  have hR (t : ℝ) : HasDerivAt R (m t - (mean μ Y + 2 * A * t)) t := by
    have h₁ := (hasDerivAt_id t).const_mul (mean μ Y)
    have h₂ := ((hasDerivAt_id t).pow 2).const_mul A
    convert (finiteLogMGF_derivative hμ Y t).sub (h₁.add h₂) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hRD : Differentiable ℝ R := fun t => (hR t).differentiableAt
  have hAnti : AntitoneOn R (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hRD.continuous.continuousOn hRD.differentiableOn
    intro t ht
    rw [(hR t).deriv]
    exact sub_nonpos.mpr (hbnd t (interior_subset ht))
  have h := hAnti (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) zero_le_one
  have h0 : finiteMGF μ Y 0 = 1 := by simp [finiteMGF, hμ.2]
  simpa [R, F, h0, sub_nonpos] using h

end FiniteLaw
end
end Transition.Local
#print axioms Transition.Local.finiteLogMGF_le_of_tilted_variance
