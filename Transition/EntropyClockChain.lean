import Transition.SmallActivityLSI

namespace Transition.Small

noncomputable section
open Classical Finset P8Hardcore

variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)

/-- The chain of entropy, site variance, and birth-energy estimates
for one step of the discrete-time sampler in §18. -/
theorem entropy_clock_chain {z C : ℝ} (hz : 0 < z) (hC : 0 < C)
    (hLSI : ∀ g, finiteEntropy (hardCore G (fun _ => z)) (fun X => g X ^ 2) ≤
      C * birthEnergy G (fun _ => z) g)
    (f : State G → ℝ) (hf : ∀ X, 0 ≤ f X) :
    let μ := hardCore G (fun _ => z)
    let K := fun i => siteKernel G (fun _ => z) i
    let P := heatBath G z
    let n : ℝ := Fintype.card V
    let g := fun X => √(f X)
    (∑ i, localEntropy μ (K i) f) / n ≤ finiteEntropy μ f - finiteEntropy μ (step P f) ∧
    (∑ i, mean μ (fun X => variance (K i X) g)) / n ≤
      (∑ i, localEntropy μ (K i) f) / n ∧
    (∑ i, mean μ (fun X => variance (K i X) g)) / n =
      birthEnergy G (fun _ => z) g / (n*(1+z)) ∧
    finiteEntropy μ f / (C*n*(1+z)) ≤ birthEnergy G (fun _ => z) g / (n*(1+z)) := by
  intro μ K P n g
  have hn : 0 < n := by
    change 0 < (Fintype.card V : ℝ)
    exact_mod_cast Fintype.card_pos (α := V)
  have hK (i : V) : IsKernel (K i) :=
    ⟨siteKernel_nonneg G _ (fun _ => hz) i, siteKernel_sum G _ (fun _ => hz) i⟩
  have hP : IsKernel P := ⟨heatBath_nonneg G z hz, heatBath_sum G z hz⟩
  have hrev (i : V) : IsReversible μ (K i) := siteKernel_balance G _ i
  have hrow (X : State G) :
      mulLog (step P f X) ≤ (∑ i, mulLog (step (K i) f X)) / n := by
    have hj := Real.convexOn_mul_log.map_sum_le
      (t := univ) (w := fun _ : V => n⁻¹) (p := fun i => step (K i) f X)
      (fun _ _ => inv_nonneg.mpr hn.le)
      (by simp [nsmul_eq_mul, n, hn.ne'])
      (fun i _ => sum_nonneg fun Y _ => mul_nonneg ((hK i).1 X Y) (hf Y))
    change mulLog (step (heatBath G z) f X) ≤ _
    rw [heatBath_step_eq G z hz]
    simpa only [smul_eq_mul, ← mul_sum, div_eq_inv_mul, mulLog] using hj
  have hj :
      mean μ (mulLog ∘ step P f) ≤ (∑ i, mean μ (mulLog ∘ step (K i) f)) / n := by
    calc
      _ ≤ ∑ X, μ X * ((∑ i, mulLog (step (K i) f X)) / n) :=
        sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hrow X)
          (hardCore_pos G _ (fun _ => hz) X).le
      _ = _ := by
        simp only [mean, Function.comp_apply, ← mul_div_assoc, ← sum_div, mul_sum]
        rw [sum_comm]
  have hd (i : V) : mean μ (mulLog ∘ step (K i) f) =
      mean μ (mulLog ∘ f) - localEntropy μ (K i) f := by
    rw [localEntropy_drop (hK i) (hrev i), finiteEntropy, finiteEntropy, mean_step (hK i) (hrev i)]
    ring
  have hv (i : V) : dirichlet μ (K i) g = mean μ (fun X => variance (K i X) g) :=
    site_variance_mean G hz i g
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hd, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hj
    change _ ≤ (n * mean μ (mulLog ∘ f) - _) / n at hj
    rw [sub_div, mul_comm n, mul_div_cancel_right₀ _ hn.ne'] at hj
    rw [finiteEntropy, finiteEntropy, mean_step hP (heatBath_balance G z hz)]
    linarith only [hj]
  · simp_rw [← hv]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => site_entropy G hz i hf) hn.le
  · simp_rw [← hv]
    have he : (∑ i, dirichlet μ (K i) g) = birthEnergy G (fun _ => z) g / (1+z) :=
      sum_site_energy G hz g
    rw [he, div_div, mul_comm (1+z)]
  · have hg : (fun X => g X ^ 2) = f := funext fun X => Real.sq_sqrt (hf X)
    have hl := hLSI g
    rw [hg] at hl
    rw [mul_assoc, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using hl))
      (mul_nonneg hn.le (by positivity))

end
end Transition.Small

#print axioms Transition.Small.entropy_clock_chain
