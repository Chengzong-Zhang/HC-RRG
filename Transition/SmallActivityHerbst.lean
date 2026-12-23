import Transition.Inputs
namespace Transition.Herbst
open P8Hardcore Finset Real Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {S : Type} [Fintype S] (μ f : S → ℝ)

def Z (t : ℝ) := mean μ (fun x => exp (t*f x))

theorem Z_pos (hμ : IsProbability μ) (t : ℝ) : 0 < Z μ f t := by
  obtain ⟨x,hx⟩ : ∃ x, 0 < μ x := by
    by_contra! h
    have hh : ∑ x, μ x ≤ 0 := sum_nonpos fun x _ => h x
    linarith only [hh,hμ.2]
  refine sum_pos' (fun y _ => mul_nonneg (hμ.1 y) (exp_pos _).le) ?_
  exact ⟨x,mem_univ _,mul_pos hx (exp_pos _)⟩

theorem log_point {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    exp a * (2*log x-2*log y) ≤
    exp a * log (exp a) + ((2*x/y) * exp (a/2) - 2*exp a) := by
  have ht := log_le_sub_one_of_pos (div_pos hx (mul_pos hy (exp_pos (a/2))))
  rw [log_div hx.ne' (by positivity),log_mul hy.ne' (exp_pos _).ne',log_exp] at ht
  have hh := mul_le_mul_of_nonneg_left ht (exp_pos a).le
  rw [mul_sub,mul_sub,show exp a * (x/(y*exp (a/2))) = x/y*exp (a/2) by
    have he : exp a = exp (a/2) * exp (a/2) := by rw [← exp_add]; congr 1;ring
    rw [he]
    field_simp
    ring] at hh
  rw [log_exp,mul_div_assoc (2:ℝ) x y]
  linarith only [hh]

theorem half_step (hμ : IsProbability μ) (t : ℝ) :
    Z μ f t * (log (Z μ f t)-2*log (Z μ f (t/2))) ≤ phiEnt μ (fun x => exp (t*f x)) := by
  let x := Z μ f t
  let y := Z μ f (t/2)
  let A (i) := exp (t*f i)
  let B (i) := exp (t/2*f i)
  have hx := Z_pos μ f hμ t
  have hy := Z_pos μ f hμ (t/2)
  have h (i : S) : μ i * (A i * (2*log x-2*log y)) ≤
      μ i * (A i * log (A i) + ((2*x/y)* B i - 2*A i)) := by
    apply mul_le_mul_of_nonneg_left _ (hμ.1 i)
    unfold A B
    rw [show t / 2 * f i = t*f i/2 by ring]
    exact log_point hx hy _
  have hh := sum_le_sum (s:=univ) fun i _ => h i
  have hc (i : S) : μ i * (A i * log (A i) + ((2*x/y)*B i - 2*A i)) =
      μ i * (A i * log (A i)) + ((2*x/y)*(μ i*B i) - 2*(μ i*A i)) := by ring
  simp only [hc,← mul_assoc (μ _) (A _) (2*log x-2*log y),
    sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum] at hh
  change x * (log x-2*log y) ≤ mean μ (fun i => A i * log (A i)) - x*log x
  have hy' : y ≠ 0 := hy.ne'
  have he : 2*x/y*y = 2*x := div_mul_cancel₀ _ hy'
  change x * (2*log x - 2*log y) ≤ mean μ (fun i => A i * log (A i)) +
    ((2*x/y)*y - 2*x) at hh
  linarith only [he,hh]

theorem Z_near (hμ : IsProbability μ) {t : ℝ}
    (ht : ∀ i, |t*f i| ≤ 1) :
    log (Z μ f t) ≤ t * mean μ f + t^2 * normSq μ f := by
  refine (log_le_sub_one_of_pos (Z_pos μ f hμ t)).trans ?_
  rw [sub_le_iff_le_add,← show ∑ i, μ i = 1 from hμ.2]
  unfold Z normSq mean
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (ht i))).2
  linarith only [mul_le_mul_of_nonneg_left h (hμ.1 i)]
end
end Transition.Herbst
#print axioms Transition.Herbst.half_step
#print axioms Transition.Herbst.Z_near