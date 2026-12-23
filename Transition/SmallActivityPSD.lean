import Transition.SmallActivityBridge
namespace Transition.Small
open P8Hardcore Finset
noncomputable section
open Classical
section
variable {S : Type} [Fintype S] {μ : S → ℝ} {P : S → S → ℝ}

def corr (μ : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (t : ℕ) :=
  mean μ fun x => f x * (step P)^[t] f x

theorem corr_first (f : S → ℝ) :
    corr μ P f 1 = normSq μ f - dirichlet μ P f := by
  simp only [corr,Function.iterate_one,normSq,dirichlet,mean,pow_two,mul_sub,sum_sub_distrib]
  ring

theorem center_norm (hp : IsProbability μ) (f : S → ℝ) :
    variance μ f = normSq μ f - (mean μ f)^2 := by
  let m := mean μ f
  have e (x) : μ x * (f x - m)^2 = μ x * f x ^ 2 - 2*m*(μ x*f x) + m^2*μ x := by ring
  change (∑ x, μ x*(f x - m)^2) = (∑ x, μ x * f x ^ 2) - m^2
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hp.2,mul_one]
  unfold m mean
  ring

theorem corr_psd (hp : IsProbability μ) (hr : IsReversible μ P)
    (hpsd : ∀ g, 0 ≤ corr μ P g 1) (f : S → ℝ) (t : ℕ) : 0 ≤ corr μ P f t := by
  induction t using Nat.twoStepInduction generalizing f with
  | zero => exact sum_nonneg fun x _ => mul_nonneg (hp.1 x) (mul_self_nonneg _)
  | one => exact hpsd f
  | more t ih _ =>
    rw [corr,Function.iterate_succ_apply',inner_step_swap hr,Function.iterate_succ_apply]
    exact ih (step P f)

theorem corr_drift (hp : IsProbability μ) (hr : IsReversible μ P)
    (hpsd : ∀ g, 0 ≤ corr μ P g 1) (f : S → ℝ) (r : ℝ) (t : ℕ) :
    r*(corr μ P f (t+1) - r*corr μ P f t) ≤ corr μ P f (t+2) - r*corr μ P f (t+1) := by
  let g x := step P f x - r*f x
  have he (j : ℕ) : (step P)^[j] g =
      fun x => (step P)^[j+1] f x - r*(step P)^[j] f x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      conv_rhs => lhs; rw [Function.iterate_succ_apply']
      conv_rhs => rhs; rhs; rw [Function.iterate_succ_apply']
      simp only [step,mul_sub,sum_sub_distrib,mul_left_comm (P x _) r,← mul_sum]
  have hh := corr_psd hp hr hpsd g t
  have hex : corr μ P g t =
      corr μ P f (t+2) - r*corr μ P f (t+1) - r*(corr μ P f (t+1) - r*corr μ P f t) := by
    have h (j : ℕ) : corr μ P f (j+1) =
        mean μ (fun x => step P f x * (step P)^[j] f x) := by
      rw [corr,Function.iterate_succ_apply',inner_step_swap hr]
    rw [corr,he,h (t+1)]
    conv_rhs => lhs; rhs; rhs; rw [h t]
    unfold corr mean
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold g
    ring
  rw [hex] at hh
  exact sub_nonneg.mp hh

theorem corr_lower (hp : IsProbability μ) (hr : IsReversible μ P)
    (hpsd : ∀ g, 0 ≤ corr μ P g 1) (f : S → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (he : dirichlet μ P f ≤ (1-r)*normSq μ f) (t : ℕ) :
    r^t * normSq μ f ≤ corr μ P f t := by
  have h0 : corr μ P f 0 = normSq μ f := by simp [corr,normSq,pow_two]
  have hd (j : ℕ) : r*corr μ P f j ≤ corr μ P f (j+1) := by
    induction j with
    | zero => rw [h0,corr_first]; linarith
    | succ j ih =>
      exact sub_nonneg.mp ((mul_nonneg hr0 (sub_nonneg.mpr ih)).trans
        (corr_drift hp hr hpsd f r j))
  induction t with
  | zero => rw [pow_zero,one_mul,h0]
  | succ t ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr0).trans (hd t)

end
attribute [local instance high] stateFintype
variable {n : ℕ} (G : Graph n) {z : ℝ}

theorem positive_spectrum [Nonempty (Fin n)] (hz : 0 < z) (f : State G → ℝ) :
    0 ≤ corr (law G z) (heatBath G z) f 1 := by
  let K := siteKernel G (fun _ => z)
  have hp := (thermal G hz).1
  have hi (i : Fin n) : 0 ≤ mean (law G z) (fun X => f X * step (K i) f X) := by
    change 0 ≤ corr (law G z) (K i) f 1
    rw [corr_first]
    apply sub_nonneg.mpr
    refine (one_site_variance G hz i f).trans ?_
    rw [center_norm hp]
    exact sub_le_self _ (sq_nonneg _)
  have h : corr (law G z) (heatBath G z) f 1 =
      (∑ i, mean (law G z) (fun X => f X * step (K i) f X)) / n := by
    simp only [corr,Function.iterate_one,heatBath_step_eq G z hz,mean,K,
      Fintype.card_fin,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
  rw [h]
  exact div_nonneg (sum_nonneg fun i _ => hi i) (Nat.cast_nonneg _)

end
end Transition.Small
