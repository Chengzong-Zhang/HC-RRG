import Transition.SmallActivityHerbst
namespace Transition.Herbst
open P8Hardcore Finset Real Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {S : Type} [Fintype S] (μ f : S → ℝ)

theorem dyadic {B : ℝ} (hB : 0 ≤ B) (L : ℝ → ℝ)
    (h : ∀ t : ℝ, L t ≤ 2*L (t/2)+B*t^2) (k : ℕ) (t : ℝ) :
    L t ≤ (2:ℝ)^k * L (t/2^k)+2*B*t^2 := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero,div_one,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have hh := ih (t/2)
    rw [show t / 2 / 2^k = t/(2*2^k) by ring] at hh
    rw [pow_succ']
    linarith only [h t,hh]

theorem mgf_uncentered (hμ : IsProbability μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, phiEnt μ (fun X => exp (t*f X)) ≤ B*t^2*Z μ f t) (t : ℝ) :
    log (Z μ f t) ≤ t*mean μ f+2*B*t^2 := by
  have hh (s : ℝ) : log (Z μ f s) ≤ 2*log (Z μ f (s/2))+B*s^2 := by
    rw [add_comm,← sub_le_iff_le_add]
    apply le_of_mul_le_mul_left _ (Z_pos μ f hμ s)
    exact (half_step μ f hμ s).trans ((h s).trans_eq (by ring))
  by_contra! hlt
  let δ := log (Z μ f t) - (t*mean μ f+2*B*t^2)
  have hd : 0 < δ := sub_pos.mpr hlt
  have hn := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,hk⟩ := (hn.eventually (eventually_gt_atTop
    (max (∑ i, |t*f i|) (t^2*normSq μ f/δ)))).exists
  have h1 : ∀ i, |t/2^k*f i| ≤ 1 := by
    intro i
    rw [div_mul_eq_mul_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),
      div_le_one (by positivity)]
    exact (single_le_sum (f:=fun j => |t*f j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans
      ((le_max_left _ _).trans hk.le)
  have h2 := dyadic hB (fun s => log (Z μ f s)) hh k t
  have h3 := mul_le_mul_of_nonneg_left (Z_near μ f hμ h1) (by positivity : (0:ℝ) ≤ 2^k)
  have h4 : t^2*normSq μ f/δ < 2^k := (le_max_right _ _).trans_lt hk
  have h5 : t^2*normSq μ f/2^k < δ :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith only [(div_lt_iff₀ hd).mp h4])
  rw [show 2^k * (t/2^k*mean μ f+(t/2^k)^2*normSq μ f) =
    t*mean μ f+t^2*normSq μ f/2^k by field_simp <;> ring] at h3
  unfold δ at h5
  linarith only [h2,h3,h5]

theorem mgf (hμ : IsProbability μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, phiEnt μ (fun X => exp (t*f X)) ≤ B*t^2*Z μ f t) (t : ℝ) :
    log (mean μ (fun X => exp (t*(f X - mean μ f)))) ≤ 2*B*t^2 := by
  have he : mean μ (fun X => exp (t*(f X - mean μ f))) = Z μ f t / exp (t*mean μ f) := by
    simp only [Z,mean,mul_sub,exp_sub,← mul_div_assoc,sum_div]
  rw [he,log_div (Z_pos μ f hμ t).ne' (exp_pos _).ne',log_exp]
  linarith only [mgf_uncentered μ f hμ hB h t]
end
end Transition.Herbst
#print axioms Transition.Herbst.mgf