import Transition.GeometryRoots
import Transition.MovingWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

def layerProfile (d : ℕ) (s σ x b : ℝ) :=
  x * (1 + L d - Real.log x) + x*b - σ*x^2/2 + s*(soft (b-x) - soft b)

theorem layerProfile_eq {d : ℕ} (hd : 0 < d) (s σ x b : ℝ) (hx : 0 < x) :
    layerProfile d s σ x b =
    x*Real.log (exp 1*d/x)+x*b-σ*x^2/2+s*Real.log ((1+exp (b-x))/(1+exp b)) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold layerProfile L soft
  rw [Real.log_div (by positivity : exp 1*d ≠ 0) hx.ne',
      Real.log_mul (exp_pos _).ne' hp.ne',Real.log_exp,
      Real.log_div (by positivity : 1+exp (b-x) ≠ 0) (by positivity)]

theorem layerProfile_x (d : ℕ) (s b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => layerProfile d s 1 y b) (slope d s x b) x := by
  have ht : HasDerivAt soft (h (b-x)) (b-x) :=
    ((Real.hasDerivAt_exp (b-x)).const_add 1).log (by positivity)
  have hi := hasDerivAt_id' x
  have he := hi.mul ((Real.hasDerivAt_log hx.ne').const_sub (1+L d))
  have hf := (((ht.comp x (hi.const_sub b)).sub_const (soft b)).const_mul s)
  have hg := ((hi.pow 2).const_mul 1).div_const 2
  convert ((he.add (hi.mul_const b)).sub hg).add hf using 1
  unfold slope
  field_simp
  <;> ring

theorem layerProfile_b (d : ℕ) (s x b : ℝ) :
    HasDerivAt (fun t => layerProfile d s 1 x t) (x+s*h (b-x)-s*h b) b := by
  have ht (y : ℝ) : HasDerivAt soft (h y) y :=
    ((Real.hasDerivAt_exp y).const_add 1).log (by positivity)
  have hi := hasDerivAt_id' b
  have he := (((hi.const_mul x).const_add (x*(1+L d - Real.log x))).sub_const (1*x^2/2))
  have hf := (((ht (b-x)).comp b (hi.sub_const x)).sub (ht b)).const_mul s
  convert he.add hf using 1
  ring

variable {d : ℕ} {s b l r : ℝ}

theorem barrier_profile (hr : ValleyRoots d s b l r) :
    barrier d s b = layerProfile d s 1 l b - layerProfile d s 1 r b := by
  have hh : barrier d s b = ∫ x in l..r, density d s b x := by
    apply integral_trim hr.lo.le hr.hi.le hr.lr.le
    intro x hx h
    apply max_eq_right
    apply neg_nonpos.mpr
    rcases h with h|h
    · rcases h.eq_or_lt with h|h
      · rw [h,hr.left]
      exact (hr.pos x hx (Or.inl h)).le
    · rcases h.eq_or_lt with h|h
      · rw [← h,hr.right]
      exact (hr.pos x hx (Or.inr h)).le
  have hi : IntervalIntegrable (fun x => slope d s x b) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.lr.le (slope_cont _ _ _ hr.lo)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => layerProfile d s 1 x b) (fun x hx =>
      layerProfile_x _ _ _ (hr.lo.trans_le ((uIcc_of_le hr.lr.le) ▸ hx : x ∈ Icc l r).1)) hi
  rw [hh,← neg_sub,← hd,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.lr.le]
  intro x hx
  apply max_eq_left
  apply neg_nonneg.mpr
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,hr.left]
  rcases hx.2.eq_or_lt with h'|h'
  · rw [h',hr.right]
  exact (hr.neg x ⟨h,h'⟩).le

end
end Transition
