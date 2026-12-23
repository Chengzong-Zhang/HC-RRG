import Transition.SmallActivityHerbst
namespace Transition.Herbst
open P8Hardcore Finset Real Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {S : Type} [Fintype S] (μ f : S → ℝ)

def Centered (B : ℝ) := ∀ s : ℝ, log (Z μ f s) ≤ B*s^2

theorem tangent {x m z y : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (hz : 0 < z) :
    x*y ≤ x*log x - x*log m + x*log z + (m/z*exp y-x) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simpa using (mul_nonneg (div_pos hm hz).le (exp_pos y).le)
  have ht := log_le_sub_one_of_pos (div_pos (mul_pos (div_pos hm hz) (exp_pos y)) h)
  rw [log_div (by positivity) h.ne',log_mul (by positivity) (exp_pos _).ne',log_exp,
    log_div hm.ne' hz.ne'] at ht
  have hh := mul_le_mul_of_nonneg_left ht h.le
  rw [mul_sub x (_ / _) 1,mul_div_cancel₀ _ h.ne'] at hh
  linarith only [hh]

theorem variational (hμ : IsProbability μ) (H : S → ℝ) (hH : ∀ i, 0 ≤ H i)
    (s : ℝ) :
    s * mean μ (fun i => H i * f i) ≤ phiEnt μ H + mean μ H * log (Z μ f s) := by
  let m := mean μ H
  let z := Z μ f s
  have hz : 0 < z := Z_pos μ f hμ s
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hH i)
  rcases hm.eq_or_lt with h|h
  · have hh (g : S → ℝ) : mean μ (fun i => H i * g i) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have hi : μ i * H i = 0 := le_antisymm
        ((single_le_sum (f:=fun j => μ j * H j) (fun j _ => mul_nonneg (hμ.1 j) (hH j))
          (mem_univ i)).trans_eq h.symm) (mul_nonneg (hμ.1 i) (hH i))
      dsimp only
      rw [← mul_assoc,hi,zero_mul]
    rw [phiEnt,hh f,hh (fun i => log (H i)),show mean μ H = 0 from h.symm]
    simp
  have hh (i : S) :
      s * (μ i * (H i * f i)) ≤ μ i * (H i * log (H i)) -
      (μ i * H i)*log m + (μ i * H i)*log z + (m/z*(μ i*exp (s*f i))-μ i*H i) := by
    linarith only [mul_le_mul_of_nonneg_left
      (tangent (hH i) h hz (y:=s*f i)) (hμ.1 i)]
  have hp := sum_le_sum (s:=univ) fun i _ => hh i
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum] at hp
  change s * mean μ (fun i => H i * f i) ≤ phiEnt μ H + m * log z + (m/z * z - m) at hp
  rw [div_mul_cancel₀ _ hz.ne',sub_self,add_zero] at hp
  exact hp

theorem quadratic {D U V : ℝ} (hU : 0 ≤ U)
    (h : ∀ t : ℝ, t * D ≤ V + U*t^2) :
    D^2 ≤ 4*U*V := by
  rcases hU.eq_or_lt with hz|hp
  · subst U
    by_cases hd : D = 0
    · simp [hd]
    have ht := h ((V+1)/D)
    rw [div_mul_cancel₀ _ hd] at ht
    linarith
  have ht := h (D/(2*U))
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*U)
  rw [show 4*U*(D/(2*U)*D) = 2*D^2 by field_simp <;> ring,
    mul_add,show 4*U*(U*(D/(2*U))^2) = D^2 by field_simp <;> ring] at hh
  linarith only [hh]

theorem transport (hμ : IsProbability μ) (H : S → ℝ) (hH : ∀ i, 0 ≤ H i)
    {B : ℝ} (hB : 0 ≤ B) (hf : Centered μ f B) :
    (mean μ (fun i => H i * f i))^2 ≤ 4*(B*mean μ H)*phiEnt μ H := by
  have hm : 0 ≤ mean μ H := sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hH i)
  refine quadratic (mul_nonneg hB hm) fun s => (variational μ f hμ H hH s).trans ?_
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hf s) hm).trans_eq (by ring))
end
end Transition.Herbst
#print axioms Transition.Herbst.transport