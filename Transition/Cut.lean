import Transition.RootSpec
namespace Transition
open P8Hardcore Real
noncomputable section
open Classical

variable {S : Type} [Fintype S] {μ : S → ℝ} {P : S → S → ℝ}
def Exit (μ : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (t : ℕ) :=
  mean μ (fun x => f x * (1 - (step P)^[t] f x))

theorem step_bounds (hP : IsKernel P) {f : S → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (t : ℕ) (x : S) : (step P)^[t] f x ∈ Set.Icc (0:ℝ) 1 := by
  induction t generalizing x with
  | zero => exact hf x
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (hP.1 x y) (ih y).1
    · calc
        _ ≤ ∑ y, P x y := Finset.sum_le_sum fun y _ =>
          mul_le_of_le_one_right (hP.1 x y) (ih y).2
        _ = 1 := hP.2 x

theorem stationary_step (hs : evolve P μ = μ) (w : S → ℝ) :
    mean μ (step P w) = mean μ w := (mean_evolve P μ w).symm.trans (by rw [hs])

theorem exit_union (hp : IsProbability μ) (hk : IsKernel P) (hs : evolve P μ = μ)
    {f : S → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) (t : ℕ) :
    Exit μ P f t ≤ t * Exit μ P f 1 := by
  have hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1 := by
    intro x
    rcases hf x with hx|hx <;> rw [hx] <;> constructor <;> norm_num
  induction t with
  | zero =>
    have hz : ∀ x, f x * (1 - f x) = 0 := by
      intro x
      rcases hf x with hx|hx <;> simp [hx]
    simp [Exit,mean,hz]
  | succ t ih =>
    let g := (step P)^[t] f
    let w := fun y => f y * (1 - g y)
    have hw (x) : 0 ≤ step P w x :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hk.1 x y)
        (mul_nonneg (hb y).1 (sub_nonneg.mpr (step_bounds hk hb t y).2))
    have hx (x) : step P f x - step P g x ≤ step P w x := by
      unfold step
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro y _
      have hg : 0 ≤ g y := (step_bounds hk hb t y).1
      unfold w
      rcases hf y with h|h <;> rw [h] <;> nlinarith [mul_nonneg (hk.1 x y) hg]
    have haux : Exit μ P f (t+1) ≤ Exit μ P f 1 + mean μ (step P w) := by
      unfold Exit mean
      rw [← Finset.sum_add_distrib,Function.iterate_succ_apply',Function.iterate_one]
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hp.1 x)
      change f x * (1 - step P g x) ≤ f x * (1 - step P f x) + step P w x
      rcases hf x with h|h <;> rw [h] <;> linarith [hw x,hx x]
    rw [stationary_step hs] at haux
    change Exit μ P f (t+1) ≤ Exit μ P f 1 + Exit μ P f t at haux
    rw [Nat.cast_succ]
    linarith

theorem point_duality (P : S → S → ℝ) (f : S → ℝ) (t : ℕ) (x : S) :
    mean ((evolve P)^[t] (pointMass x)) f = (step P)^[t] f x := by
  induction t generalizing f with
  | zero => simp [mean,pointMass]
  | succ t ih =>
    rw [Function.iterate_succ_apply', mean_evolve, ih, Function.iterate_succ_apply]

theorem obs_tv {q : S → ℝ} (hp : IsProbability μ) (hq : IsProbability q)
    {f : S → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    mean q f - mean μ f ≤ totalVariation q μ := by
  have a (x) : 2*(q x*f x - μ x*f x) ≤ |q x-μ x| + (q x-μ x) := by
    rcases hf x with h|h <;> rw [h] <;>
      linarith [le_abs_self (q x-μ x),neg_le_abs (q x-μ x)]
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => a x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hp.2,hq.2] at b
  unfold mean totalVariation
  linarith

/-- A cut works for an arbitrary stationary chain, even one that never mixes. -/
theorem slow_of_exit (hp : IsProbability μ) (hk : IsKernel P) (hs : evolve P μ = μ)
    {f : S → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) (hm : 0 < mean μ f)
    (hsmall : mean μ f ≤ 1/2) {a : ℝ} (hflow : Exit μ P f 1 ≤ a * mean μ f)
    (t : ℕ) (ht : Hit μ P (1/4) t) : 1/4 ≤ t*a := by
  have hobs (x) : (step P)^[t] f x ≤ mean μ f + 1/4 := by
    have hq (j : ℕ) : IsProbability ((evolve P)^[j] (pointMass x)) := by
      induction j with
      | zero => exact probability_pointMass x
      | succ i ih => rw [Function.iterate_succ_apply']; exact evolve_probability hk ih
    have h := (obs_tv hp (hq t) hf).trans (ht x)
    rw [point_duality] at h
    linarith
  have hlo : 1/4 * mean μ f ≤ Exit μ P f t := by
    unfold Exit mean
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hp.1 x)
    change 1/4 * f x ≤ f x * (1 - (step P)^[t] f x)
    rcases hf x with h|h <;> rw [h] <;> linarith [hobs x]
  have hu := (hlo.trans (exit_union hp hk hs hf t)).trans
    (mul_le_mul_of_nonneg_left hflow (Nat.cast_nonneg t))
  rw [← mul_assoc] at hu
  exact le_of_mul_le_mul_right hu hm

theorem energy_nonneg (hp : IsProbability μ) (hk : IsKernel P) (hs : evolve P μ = μ)
    (g : S → ℝ) : 0 ≤ dirichlet μ P g := by
  let w := fun x => g x ^ 2
  have h : mean μ w - mean μ (step P w) ≤ 2 * dirichlet μ P g := by
    unfold dirichlet mean
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_sub, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hp.1 x)
    have ht := Finset.sum_nonneg (s:=Finset.univ) (fun y _ =>
      mul_nonneg (hk.1 x y) (sq_nonneg (g x - g y)))
    have he (y : S) : P x y * (g x - g y)^2 =
        P x y * (g x)^2 - (2*g x)*(P x y*g y) + P x y * w y := by unfold w; ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,hk.2] at ht
    change w x - step P w x ≤ 2 * (g x * (g x - step P g x))
    unfold step w at *
    linarith
  rw [stationary_step hs] at h
  linarith

theorem gap_of_exit (hp : IsProbability μ) (hk : IsKernel P) (hs : evolve P μ = μ)
    {f : S → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) (hm : 0 < mean μ f)
    (hsmall : mean μ f ≤ 1/2) {a : ℝ} (ha : 0 ≤ a)
    (hflow : Exit μ P f 1 ≤ a * mean μ f) : spectralGap μ P ≤ 2*a := by
  have he : dirichlet μ P f = Exit μ P f 1 := by
    unfold dirichlet Exit mean
    rw [Function.iterate_one]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    rcases hf x with h|h
    · rw [h]; ring
    · rw [h]
  have hv : variance μ f = mean μ f * (1 - mean μ f) := by
    set q := mean μ f with hq
    have id (x) : μ x * (f x - q)^2 = (1-2*q)*(μ x*f x) + μ x*q^2 := by
      rcases hf x with h|h <;> rw [h] <;> ring
    change (∑ x, μ x * (f x - q)^2) = _
    simp only [id,Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.sum_mul,hp.2]
    change (1-2*q)*mean μ f + 1*q^2 = _
    rw [← hq]
    ring
  have hv' : 0 < variance μ f := by rw [hv]; exact mul_pos hm (by linarith)
  unfold spectralGap
  refine le_trans (csInf_le ?_ ⟨f,hv',rfl⟩) ?_
  · refine ⟨0,?_⟩
    rintro y ⟨g,hg,rfl⟩
    exact div_nonneg (energy_nonneg hp hk hs g) hg.le
  · rw [div_le_iff₀ hv',he,hv]
    have hc := mul_nonneg (mul_nonneg ha hm.le) (sub_nonneg.mpr hsmall)
    exact hflow.trans (by linarith)

end
end Transition
