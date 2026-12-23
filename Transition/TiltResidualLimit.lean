import Transition.EmpiricalHardCore

namespace Transition.Empirical
noncomputable section
open Classical Finset P8Hardcore Real Filter
open scoped Topology

variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {z : ℝ}

theorem bounded_test_residual (hz : 0 < z) (ψ : V → State G → ℝ) {M : ℝ}
    (hψ : ∀ i x, |ψ i x| ≤ M) (i : V) (x : State G) :
    |residual (siteKernel G (fun _ => z)) ψ i x| ≤ 2*M := by
  let P := siteKernel G (fun _ => z) i
  have hk (y : State G) : 0 ≤ P x y := siteKernel_nonneg G _ (fun _ => hz) i x y
  have hstep : |step P (ψ i) x| ≤ M := by
    unfold step
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ y, P x y * M := by
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul,abs_of_nonneg (hk y)]
        exact mul_le_mul_of_nonneg_left (hψ i y) (hk y)
      _ = M := by rw [← sum_mul,siteKernel_sum G _ (fun _ => hz),one_mul]
  exact (abs_sub _ _).trans (by linarith only [hψ i x,hstep])

/-- For a bounded local test, a bounded number of altered summands per update
and bounded birth energy yield an explicit vanishing Gibbs residual under
the normalized squared density. -/
theorem tilted_gibbs_residual (hz : 0 < z) (ψ : V → State G → ℝ)
    (F : State G → ℝ) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hψ : ∀ i x, |ψ i x| ≤ M)
    (hF : normSq (hardCore G (fun _ => z)) F = 1)
    (he : birthEnergy G (fun _ => z) F ≤ E) (r : ℕ)
    (hlocal : ∀ i x y, 0 < siteKernel G (fun _ => z) i x y →
      ∃ J : Finset V, J.card ≤ r ∧ ∀ j ∉ J,
        residual (siteKernel G (fun _ => z)) ψ j x =
          residual (siteKernel G (fun _ => z)) ψ j y) :
    mean (hardCore G (fun _ => z))
      (fun x => F x^2 * (averageResidual (siteKernel G (fun _ => z)) ψ x)^2) ≤
      (8*M^2*(E+1))/sqrt (Fintype.card V : ℝ) + 8*M^2*r/Fintype.card V := by
  let K := siteKernel G (fun _ => z)
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card V)
  have ht : 0 < sqrt n := sqrt_pos.mpr hn
  have ha := bounded_test_residual G hz ψ hψ
  have ha' (x : State G) : |averageResidual K ψ x| ≤ 2*M := by
    unfold averageResidual
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
    apply (div_le_iff₀ hn).mpr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
      (sum_le_sum fun i (_ : i ∈ (univ : Finset V)) => ha i x)
  have hchange (i : V) (x y : State G) (hxy : 0 < K i x y) :
      |averageResidual K ψ x-averageResidual K ψ y| ≤ 4*M*r/n := by
    obtain ⟨J,hJ,hjl⟩ := hlocal i x y hxy
    have hh := average_residual_change ha J hjl
    calc
      _ ≤ 2*(2*M)*(r:ℝ)/n := hh.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ)
          (show 0 ≤ 2*(2*M) by positivity)) hn.le)
      _ = _ := by ring
  have h := hardCore_tilt_residual_bound G hz ψ F
    (B:=2*M) (M:=2*M) (D:=4*M*r/n) (t:=(sqrt n)⁻¹)
    (by positivity) (by positivity) (inv_pos.mpr ht) ha ha' hchange
  rw [hF,mul_one] at h
  refine h.trans ?_
  have hbir : 2*birthEnergy G (fun _ => z) F/(1+z) ≤ 2*E := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_nonneg hE hz.le,he]
  have hscale : (2*M*(2*M)/(sqrt n)⁻¹)*(2*E)/n = 8*M^2*E/sqrt n := by
    rw [div_inv_eq_mul]
    calc
      _ = 8*M^2*E*sqrt n/n := by ring
      _ = 8*M^2*E*sqrt n/(sqrt n)^2 := by rw [sq_sqrt hn.le]
      _ = _ := by field_simp [ht.ne']; rw [mul_assoc,Real.mul_self_sqrt hn.le]
  have hcomp := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbir (by positivity : 0 ≤ 2*M*(2*M)/(sqrt n)⁻¹)) hn.le
  rw [hscale] at hcomp
  change _ ≤ (8*M^2*(E+1))/sqrt n + 8*M^2*r/n
  refine (add_le_add_right hcomp _).trans_eq ?_
  ring

theorem tilted_residual_tail {Ω : Type*} [Fintype Ω] (μ F a : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) {ε : ℝ} (hε : 0 < ε) :
    mean μ (fun x => if ε ≤ |a x| then F x^2 else 0) ≤
      mean μ (fun x => F x^2*a x^2)/ε^2 := by
  unfold mean
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  by_cases hx : ε ≤ |a x|
  · simp only [if_pos hx]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ hε.le hx 2
  · simp only [if_neg hx,zero_mul]
    positivity

theorem gibbs_residual_error_tendsto (M E : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ => 8*M^2*(E+1)/sqrt (n:ℝ)+8*M^2*r/(n:ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => sqrt (n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((max a 0)^2))]
      with n hn
    exact (le_max_left _ _).trans ((Real.le_sqrt (le_max_right _ _) (Nat.cast_nonneg n)).mpr hn)
  have h := hs.inv_tendsto_atTop
  have h' := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  simpa only [div_eq_mul_inv,mul_zero,add_zero] using
    (h.const_mul (8*M^2*(E+1))).add (h'.const_mul (8*M^2*r))

end
end Transition.Empirical

#print axioms Transition.Empirical.tilted_gibbs_residual
