import Transition.SmallActivityVariance
import Mathlib.Algebra.Order.Ring.Abs

namespace Transition.BranchPosterior
open Classical P8Hardcore Finset
noncomputable section

variable {Ω : Type} [Fintype Ω]

private theorem variance_second (μ W : Ω → ℝ) (hμ : IsProbability μ) :
    variance μ W = mean μ (fun x => (W x)^2) - (mean μ W)^2 := by
  let m := mean μ W
  unfold variance
  change mean μ (fun x => (W x-m)^2) = _
  have he (x : Ω) : (W x-m)^2 = (W x)^2 -(2*m)*W x+m^2 := by ring
  simp only [he,mean,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  calc
    _ = (∑ x, μ x*(W x)^2) - (2*m)*(∑ x, μ x*W x) + (∑ x, μ x)*m^2 := by
      rw [mul_sum,sum_mul]
      congr 2
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [hμ.2,one_mul]
      change (∑ x, μ x*(W x)^2) - (2*m)*m+m^2 = (∑ x, μ x*(W x)^2)-m^2
      ring

def posterior (l x : ℝ) := l*x/(1+l*x)

def observedLaw (μ U : Ω → ℝ) (l q : ℝ) (x : Ω) := (1-q)*(1+l*U x)*μ x

/-- Bayes' rule for a packet of descendant observations. The packet law
is relative to its appearance conditional on the center being vacant. -/
theorem posterior_variance (μ U : Ω → ℝ) (hμ : IsProbability μ) (hU : ∀ x, 0 ≤ U x)
    {l q : ℝ} (hl : 0 ≤ l) (hq : 0 ≤ q) (hq' : q < 1)
    (hmean : (1-q)*l*mean μ U = q) :
    let ν := observedLaw μ U l q
    let p := posterior l ∘ U
    IsProbability ν ∧ mean ν p = q ∧ variance ν p ≤ (1-q)*l^2*variance μ U := by
  intro ν p
  let a := mean μ U
  have hq₀ : 0 < 1-q := sub_pos.mpr hq'
  have hpos (x : Ω) : 0 < 1+l*U x := by linarith only [mul_nonneg hl (hU x)]
  have hνsum : (∑ x, ν x) = 1 := by
    have he (x : Ω) : ν x = (1-q)*μ x+((1-q)*l)*(μ x*U x) := by
      unfold ν observedLaw
      ring
    simp only [he,sum_add_distrib,← mul_sum,hμ.2,mul_one]
    change (1-q)+(1-q)*l*a = 1
    linarith only [hmean]
  have hν : IsProbability ν := ⟨fun x => mul_nonneg
    (mul_nonneg hq₀.le (hpos x).le) (hμ.1 x),hνsum⟩
  have hp : mean ν p = q := by
    unfold mean
    calc
      _ = ∑ x, ((1-q)*l)*(μ x*U x) := sum_congr rfl fun x _ => by
        unfold ν p observedLaw posterior Function.comp
        field_simp [(hpos x).ne']
        <;> ring
      _ = q := by rw [← mul_sum]; exact hmean
  refine ⟨hν,hp,?_⟩
  rw [variance,hp,variance]
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have hd : p x-q = ((1-q)*l*(U x-a))/(1+l*U x) := by
    change l*U x/(1+l*U x)-q = _
    field_simp [(hpos x).ne']
    have ha : (1-q)*l*a = q := hmean
    linarith only [ha]
  have he : ν x*(p x-q)^2 = ((1-q)^3*l^2*(μ x*(U x-a)^2))/(1+l*U x) := by
    rw [hd]
    unfold ν observedLaw
    field_simp [(hpos x).ne']
    <;> ring
  rw [he]
  apply (div_le_iff₀ (hpos x)).mpr
  change (1-q)^3*l^2*(μ x*(U x-a)^2) ≤
    ((1-q)*l^2*(μ x*(U x-a)^2))*(1+l*U x)
  have hh := mul_nonneg (mul_nonneg hl (hU x))
    (mul_nonneg (mul_nonneg hq₀.le (sq_nonneg l)) (mul_nonneg (hμ.1 x) (sq_nonneg (U x-a))))
  have hh' := mul_nonneg (mul_nonneg (mul_nonneg hq₀.le hq) (show 0 ≤ 2-q by linarith))
    (mul_nonneg (sq_nonneg l) (mul_nonneg (hμ.1 x) (sq_nonneg (U x-a))))
  nlinarith only [hh,hh']

def productWeight (μ : Ω → ℝ) {b : ℕ} (w : Fin b → Ω) := ∏ i, μ (w i)

def packet (W : Ω → ℝ) {b : ℕ} (w : Fin b → Ω) := ∏ i, W (w i)

theorem packet_mean (μ W : Ω → ℝ) (b : ℕ) :
    mean (productWeight (b := b) μ) (packet W) = (mean μ W)^b := by
  unfold mean productWeight packet
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin b) x => μ x*W x)]
  simp

theorem productWeight_probability (μ : Ω → ℝ) (hμ : IsProbability μ) (b : ℕ) :
    IsProbability (productWeight (b := b) μ) := by
  refine ⟨fun w => prod_nonneg (fun _ _ => hμ.1 _),?_⟩
  unfold productWeight
  rw [← Fintype.prod_sum (fun (_ : Fin b) x => μ x),hμ.2]
  simp

theorem packet_variance (μ W : Ω → ℝ) (hμ : IsProbability μ) (hW : ∀ x, 0 ≤ W x) (b : ℕ) :
    variance (productWeight (b := b) μ) (packet W) ≤
      (b:ℝ)*(mean μ (fun x => (W x)^2))^(b-1)*variance μ W := by
  have hμprod := productWeight_probability μ hμ b
  let a := mean μ W
  let m := mean μ (fun x => (W x)^2)
  have ha : 0 ≤ a := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hW x)
  have hv : 0 ≤ variance μ W := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _)
  have hm : a^2 ≤ m := by
    rw [variance_second μ W hμ] at hv
    exact sub_nonneg.mp hv
  rw [variance_second _ _ hμprod,packet_mean,variance_second μ W hμ]
  have hsq (w : Fin b → Ω) : (packet W w)^2 = packet (fun x => (W x)^2) w := by
    simp [packet,Finset.prod_pow]
  simp_rw [hsq]
  rw [packet_mean]
  change m^b-(a^b)^2 ≤ (b:ℝ)*m^(b-1)*(m-a^2)
  rw [pow_right_comm a b 2]
  change m^b-(a^2)^b ≤ (b:ℝ)*m^(b-1)*(m-a^2)
  have hm₀ := (sq_nonneg a).trans hm
  have h := abs_pow_sub_pow_le m (a^2) b
  rw [abs_of_nonneg hm₀,abs_of_nonneg (sq_nonneg a),max_eq_left hm,
    abs_of_nonneg (sub_nonneg.mpr hm)] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.posterior_variance
#print axioms Transition.BranchPosterior.packet_variance
