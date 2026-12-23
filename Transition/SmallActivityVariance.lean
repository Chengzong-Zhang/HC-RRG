import Transition.SmallActivityPSD
import Transition.SmallActivityTiny

namespace Transition.Small
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 500000
section
variable {S : Type} [Fintype S] {μ q : S → ℝ} {P : S → S → ℝ}

theorem mean_close (hp : IsProbability μ) (hq : IsProbability q)
    (ht : totalVariation q μ ≤ 1/2) (f : S → ℝ) :
    (mean q f - mean μ f)^2 ≤ 4*(variance q f + variance μ f) := by
  let m := mean q f
  let a := mean μ f
  have hx (x) : (q x + μ x - |q x - μ x|) * (m-a)^2 ≤
      4 * (q x * (f x - m)^2 + μ x * (f x - a)^2) := by
    have hs := sq_nonneg (2*f x - m - a)
    by_cases h : μ x ≤ q x
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [mul_nonneg (hp.1 x) hs,
        mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (f x - m))]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      nlinarith only [mul_nonneg (hq.1 x) hs,
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sq_nonneg (f x - a))]
  have h := sum_le_sum (s := univ) fun x _ => hx x
  rw [← sum_mul,sum_sub_distrib,sum_add_distrib,hq.2,hp.2,← mul_sum,sum_add_distrib] at h
  refine le_trans ?_ h
  unfold totalVariation at ht
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

theorem variance_compare (hp : IsProbability μ) (f : S → ℝ) (m : ℝ) :
    variance μ f ≤ mean μ (fun x => (f x - m)^2) := by
  have e (x) : μ x * (f x-m)^2 = μ x * (f x)^2 - 2*m*(μ x*f x) + m^2*μ x := by ring
  have hv : mean μ (fun x => (f x-m)^2) = normSq μ f - 2*m*mean μ f + m^2 := by
    simp only [mean,normSq,e,sum_add_distrib,sum_sub_distrib,← mul_sum,hp.2,mul_one]
  rw [hv,center_norm hp]
  nlinarith [sq_nonneg (m - mean μ f)]

theorem variance_step (hk : IsKernel P) (hq : IsProbability q) (f : S → ℝ) :
    variance (evolve P q) f = variance q (step P f) + mean q (fun x => variance (P x) f) := by
  have he (x) : variance (P x) f = step P (fun y => f y ^ 2) x - step P f x ^ 2 :=
    center_norm ⟨hk.1 x,hk.2 x⟩ f
  rw [center_norm (evolve_probability hk hq),center_norm hq,mean_evolve]
  unfold normSq
  rw [mean_evolve]
  simp only [mean,he,mul_sub,sum_sub_distrib]
  ring

theorem energy_double (hk : IsKernel P) (hs : evolve P μ = μ) (f : S → ℝ) :
    2 * dirichlet μ P f = mean μ (fun x => step P (fun y => (f y - f x)^2) x) := by
  have he (x) : step P (fun y => (f y - f x)^2) x =
      step P (fun y => f y ^ 2) x - 2*f x*step P f x + f x ^ 2 := by
    have hv (y) : P x y * (f y-f x)^2 =
        P x y * f y ^ 2 - 2*f x*(P x y*f y) + f x ^ 2*P x y := by ring
    simp only [step,hv,sum_add_distrib,sum_sub_distrib,← mul_sum,hk.2,mul_one]
  have hm := stationary_step hs (fun y => f y ^ 2)
  unfold dirichlet mean
  simp only [he,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  unfold mean at hm
  rw [hm]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

end

section
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) {z : ℝ}

def unitLip (f : State G → ℝ) :=
  ∀ X Y, |f X - f Y| ≤ occupationHamming G X Y

theorem single_site (X Y : State G) (i : V)
    (he : ∀ j, j ≠ i → (j ∈ Y.val ↔ j ∈ X.val)) :
    occupationHamming G Y X ≤ 1 := by
  rw [hamming_update_eq G X X _ _ i he (fun _ _ => Iff.rfl),occupationHamming_self]
  simp only [occupationMismatch,iff_self,ite_true]
  split <;> norm_num

theorem move_cost (hz : 0 < z) {f : State G → ℝ} (hf : unitLip G f) (X : State G) :
    step (heatBath G z) (fun Y => (f Y - f X)^2) X ≤ 1 := by
  rw [heatBath_step_eq G z hz]
  apply (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  have h1 : (Fintype.card V:ℝ) = ∑ _ : V, (1:ℝ) := by simp
  rw [h1]
  apply sum_le_sum
  intro i _
  rw [site_step_eq_common_coin G z hz]
  have hb (Y : State G) (hY : ∀ j, j ≠ i → (j ∈ Y.val ↔ j ∈ X.val)) : (f Y - f X)^2 ≤ 1 := by
    have h := (hf Y X).trans (single_site G X Y i hY)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h0 : 0 ≤ z / (1+z) := by positivity
  have h2 : 0 ≤ 1 - z / (1+z) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have he := hb (eraseState G X i) (fun _ hj => eraseState_mem_of_ne G X hj)
  have ho := hb (occupyIfAvailable G X i) (fun _ hj => occupyIfAvailable_mem_of_ne G X hj)
  linarith only [mul_le_mul_of_nonneg_left he h2,mul_le_mul_of_nonneg_left ho h0]

theorem time_var (hz : 0 < z) {d : ℕ}
    (hd : ∀ i, degreeInto G univ i ≤ d) (hs : z * d ≤ 1 / 2)
    {f : State G → ℝ} (hf : unitLip G f) (t : ℕ) (X : State G) :
    variance ((evolve (heatBath G z))^[t] (pointMass X)) f ≤ t := by
  obtain ⟨_,hk,_,_⟩ := thermal G hz
  induction t generalizing f with
  | zero => simp [variance,mean,pointMass]
  | succ t ih =>
    have hf' : unitLip G (step (heatBath G z) f) := by
      intro Y Z
      have h := heatBath_hamming_contraction G z hz hd hs 1 zero_le_one f
        (by simpa [unitLip] using hf) Y Z
      rw [mul_one] at h
      exact h.trans (mul_le_of_le_one_left ((abs_nonneg _).trans (hf Y Z))
        (sub_le_self _ (by positivity)))
    have hq := time_prob hk t X
    rw [Function.iterate_succ_apply',variance_step hk hq,Nat.cast_succ]
    refine add_le_add (ih hf') ?_
    refine le_trans ?_ hq.2.le
    apply sum_le_sum
    intro Y _
    exact mul_le_of_le_one_right (hq.1 Y)
      ((variance_compare ⟨hk.1 Y,hk.2 Y⟩ f (f Y)).trans (move_cost G hz hf Y))

theorem stationary_var (hz : 0 < z) {f : State G → ℝ} (hf : unitLip G f) (a : ℝ)
    (hgap : a ≤ spectralGap (hardCore G (fun _ => z)) (heatBath G z)) :
    a * variance (hardCore G (fun _ => z)) f ≤ 1/2 := by
  obtain ⟨hp,hk,_,hs⟩ := thermal G hz
  let μ := hardCore G (fun _ => z)
  let P := heatBath G z
  have he : 2 * dirichlet μ P f ≤ 1 := by
    rw [energy_double hk hs]
    exact (sum_le_sum (s := univ) fun x _ =>
      mul_le_of_le_one_right (hp.1 x) (move_cost G hz hf x)).trans hp.2.le
  have hv : 0 ≤ variance μ f := sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _)
  rcases hv.eq_or_lt with h|h
  · rw [← h,mul_zero]
    norm_num
  have hb : BddBelow {r | ∃ g, 0 < variance μ g ∧ r = dirichlet μ P g / variance μ g} := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact div_nonneg (energy_nonneg hp hk hs g) hg.le
  have hl := (le_div_iff₀ h).mp (hgap.trans (csInf_le hb ⟨f,h,rfl⟩))
  exact hl.trans (by linarith only [he])

end
end
end Transition.Small
