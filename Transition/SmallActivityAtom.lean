import Transition.SmallActivityLocalLSI
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 500000
variable {S : Type} [Fintype S] {μ : S → ℝ} {δ : ℝ}

theorem entropy_chi (hp : IsProbability μ) {f : S → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hm : 0 < mean μ f) : mean μ f * phiEnt μ f ≤ variance μ f := by
  let m := mean μ f
  have hm' : 0 < m := hm
  have bound (x : S) :
      m*(μ x * (f x * log (f x))) - (m * log m) * (μ x * f x) ≤
        μ x * (f x)^2 - m * (μ x * f x) := by
    rcases (hf x).eq_or_lt with hx|hx
    · simp [← hx]
    have hl := Real.log_le_sub_one_of_pos (div_pos hx hm')
    rw [Real.log_div hx.ne' hm'.ne'] at hl
    have hh := mul_le_mul_of_nonneg_right hl (mul_nonneg hm'.le
      (mul_nonneg (hp.1 x) hx.le))
    rw [sub_mul (f x / m),← mul_assoc (f x / m),div_mul_cancel₀ _ hm'.ne'] at hh
    linarith only [hh]
  have h := sum_le_sum (s:=univ) fun x _ => bound x
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  rw [Small.center_norm hp]
  change m*(mean μ (fun x => f x * log (f x)) - m * log m) ≤ normSq μ f - m^2
  change m*mean μ (fun x => f x * log (f x)) - (m*log m)*m ≤ normSq μ f - m*m at h
  linarith only [h]

theorem variance_sq_atom (hp : IsProbability μ) (hδ : 0 < δ)
    (hb : ∀ x, δ ≤ μ x) (f : S → ℝ) :
    δ * variance μ (fun x => (f x)^2) ≤ 4 * normSq μ f * variance μ f := by
  let a := mean μ f
  let m := normSq μ f
  have hsq (x : S) : δ * (f x)^2 ≤ m :=
    (mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)).trans
      (single_le_sum (f:=fun y => μ y * (f y)^2)
        (fun y _ => mul_nonneg (hp.1 y) (sq_nonneg _)) (mem_univ x))
  have hav : δ*a^2 ≤ m := by
    have hv : 0 ≤ variance μ f := sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _)
    rw [Small.center_norm hp] at hv
    have hd : δ ≤ 1 := by
      obtain ⟨x⟩ : Nonempty S := by
        apply Classical.byContradiction
        intro hn
        haveI : IsEmpty S := not_nonempty_iff.mp hn
        simpa using hp.2
      exact (hb x).trans ((single_le_sum (f:=μ) (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2)
    exact (mul_le_of_le_one_left (sq_nonneg _) hd).trans (sub_nonneg.mp hv)
  refine (mul_le_mul_of_nonneg_left (Small.variance_compare hp _ (a^2)) hδ.le).trans ?_
  rw [variance,mean,mean,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx : δ * (f x + a)^2 ≤ 4 * m := by
    nlinarith only [hsq x,hav,mul_nonneg hδ.le (sq_nonneg (f x - a))]
  calc
    _ = δ * (f x + a)^2 * (μ x * (f x - a)^2) := by ring
    _ ≤ 4*m*(μ x * (f x-a)^2) :=
      mul_le_mul_of_nonneg_right hx (mul_nonneg (hp.1 x) (sq_nonneg _))

theorem entropy_sq_atom (hp : IsProbability μ) (hδ : 0 < δ)
    (hb : ∀ x, δ ≤ μ x) (f : S → ℝ) :
    phiEnt μ (fun x => (f x)^2) ≤ 4 / δ * variance μ f := by
  by_cases hm : 0 < normSq μ f
  · have h := entropy_chi hp (f:=fun x => (f x)^2) (fun x => sq_nonneg _) hm
    have hs := (mul_le_mul_of_nonneg_left h hδ.le).trans (variance_sq_atom hp hδ hb f)
    apply le_of_mul_le_mul_left _ (mul_pos hδ hm)
    rw [mul_assoc δ]
    refine hs.trans_eq ?_
    field_simp
    ring
  · have heq (x) : f x = 0 := by
      apply Classical.byContradiction
      intro hn
      exact hm ((mul_pos (hδ.trans_le (hb x)) (sq_pos_of_ne_zero hn)).trans_le
        (single_le_sum (f:=fun y => μ y * (f y)^2)
          (fun y _ => mul_nonneg (hp.1 y) (sq_nonneg _)) (mem_univ x)))
    simp [phiEnt,variance,mean,heq]
end
end Transition.Local
#print axioms Transition.Local.entropy_sq_atom
