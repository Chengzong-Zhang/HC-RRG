import Transition.SmallActivityGap
import Transition.SmallActivityTail
import Transition.SmallActivityPSD

namespace Transition.Small
open P8Hardcore Finset Real Filter
noncomputable section
open Classical
attribute [local instance high] stateFintype
set_option maxHeartbeats 500000

section
variable {S : Type} [Fintype S] {μ : S → ℝ} {P : S → S → ℝ}

def centered (μ f : S → ℝ) (x : S) := f x - mean μ f

theorem centered_energy (hk : IsKernel P) (hr : IsReversible μ P) (f : S → ℝ) :
    dirichlet μ P (centered μ f) = dirichlet μ P f := by
  let m := mean μ f
  have hs (x : S) : centered μ f x - step P (centered μ f) x = f x - step P f x := by
    simp only [centered,step,mul_sub,sum_sub_distrib,← sum_mul,hk.2,one_mul]
    ring
  have he (x) : μ x * (centered μ f x * (f x - step P f x)) =
      μ x * (f x * (f x - step P f x)) - m * (μ x * (f x - step P f x)) := by
    unfold centered m
    ring
  have h0 : ∑ x, μ x * (f x - step P f x) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (mean_step hk hr f).symm
  simp only [dirichlet,mean,hs,he,sum_sub_distrib,← mul_sum,h0,mul_zero,sub_zero]

theorem bit_mean_01 (hp : IsProbability μ) {f : S → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) : 0 ≤ mean μ f ∧ mean μ f ≤ 1 := by
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (hp.1 x) (by rcases hf x with h|h <;> simp [h])
  · exact (sum_le_sum (s := univ) fun x _ =>
      mul_le_of_le_one_right (hp.1 x) (show f x ≤ 1 by rcases hf x with h|h <;> simp [h])).trans hp.2.le

theorem bit_var (hp : IsProbability μ) {f : S → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) : variance μ f = mean μ f * (1 - mean μ f) := by
  have he : normSq μ f = mean μ f := by
    unfold normSq
    congr 1
    funext x
    rcases hf x with h|h <;> simp [h]
  rw [center_norm hp,he]
  ring

theorem bit_abs (hp : IsProbability μ) {f : S → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    mean μ (fun x => |centered μ f x|) = 2 * variance μ f := by
  let m := mean μ f
  obtain ⟨h0,h1⟩ := bit_mean_01 hp hf
  have he (x) : μ x * |centered μ f x| = (1 - 2*m)*(μ x*f x) + m*μ x := by
    unfold centered m
    rcases hf x with h|h
    · rw [h,zero_sub,abs_neg,abs_of_nonneg h0]; ring
    · rw [h,abs_of_nonneg (sub_nonneg.mpr h1)]; ring
  rw [bit_var hp hf]
  change (∑ x, μ x * |centered μ f x|) = 2 * (m * (1-m))
  simp only [he,sum_add_distrib,← mul_sum,hp.2,mul_one]
  unfold m mean
  ring

theorem bit_hit (hp : IsProbability μ) (hk : IsKernel P) {f : S → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) {ε : ℝ} {t : ℕ} (ht : Hit μ P ε t) :
    corr μ P (centered μ f) t ≤ 2 * ε * variance μ f := by
  have he (x : S) : |(step P)^[t] (centered μ f) x| ≤ ε := by
    let q := (evolve P)^[t] (pointMass x)
    have hq := time_prob hk t x
    have h := (obs_tv hp hq hf).trans (ht x)
    have h' := obs_tv hq hp hf
    have heq : totalVariation μ q = totalVariation q μ := by
      unfold totalVariation
      simp only [abs_sub_comm (μ _) (q _)]
    rw [← point_duality]
    change |mean q (centered μ f)| ≤ ε
    have eqm : mean q (centered μ f) = mean q f - mean μ f := by
      unfold mean centered
      simp only [mul_sub,sum_sub_distrib,← sum_mul,show ∑ x, q x = 1 from hq.2,one_mul]
      rfl
    rw [eqm]
    exact abs_le.mpr ⟨by linarith only [h'.trans (heq.le.trans (ht x))],h⟩
  calc
    _ ≤ mean μ (fun x => |centered μ f x|) * ε := by
      unfold corr mean
      rw [sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hp.1 x)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he x) (abs_nonneg _))
    _ = _ := by rw [bit_abs hp hf]; ring

end
variable {n : ℕ} (G : Graph n) {z : ℝ}

theorem bit_corr [Nonempty (Fin n)] (hz : 0 < z) (i : Fin n) (t : ℕ) :
    survival n ^ t * variance (law G z) (bit G i) ≤
      corr (law G z) (heatBath G z) (centered (law G z) (bit G i)) t := by
  obtain ⟨hp,hk,hr,_⟩ := thermal G hz
  have hn : 1 ≤ (n:ℝ) := by
    have he := Fintype.card_pos (α := Fin n)
    rw [Fintype.card_fin] at he
    exact_mod_cast he
  have hr0 : 0 ≤ survival n := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hn |>.trans (by simp))
  refine corr_lower hp hr (positive_spectrum G hz) (centered (hardCore G (fun _ => z)) (bit G i)) hr0 ?_ t
  rw [centered_energy hk hr,bit_energy G hz i,Fintype.card_fin]
  have hb := div_le_div_of_nonneg_right (one_site_variance G hz i (bit G i)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  refine hb.trans_eq ?_
  unfold survival
  rw [sub_sub_cancel,div_mul_eq_mul_div,one_mul]
  rfl

theorem hit_precision [Nonempty (Fin n)] (hz : 0 < z) {ε : ℝ} {t : ℕ}
    (ht : Hit (law G z) (heatBath G z) ε t) : survival n ^ t ≤ 2 * ε := by
  let i : Fin n := Classical.arbitrary _
  have hf (X) : bit G i X = 0 ∨ bit G i X = 1 := by unfold bit; split <;> simp
  obtain ⟨hp,hk,_,_⟩ := thermal G hz
  exact le_of_mul_le_mul_right ((bit_corr G hz i t).trans (bit_hit hp hk hf ht))
    (bit_var_pos G hz i)

theorem combined_lower [Nonempty (Fin n)] (hn : 2 ≤ n) (hz : 0 < z)
    {ε : ℝ} (he : 0 < ε) {t : ℕ} (ht : Hit (law G z) (heatBath G z) ε t)
    (hl : (n:ℝ) * Real.log n / 32 ≤ (t:ℝ)) :
    (1/66:ℝ) * n * Real.log (n/ε) ≤ (t:ℝ) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h := Real.log_le_log (exp_pos _) ((survival_exp hn t).trans (hit_precision G hz ht))
  rw [Real.log_exp,Real.log_mul (by norm_num) he.ne'] at h
  have h' := (div_le_iff₀ hn0).mp h
  have h'' := mul_le_mul_of_nonneg_right (Real.log_le_log (by norm_num) h2) hn0.le
  rw [Real.log_div hn0.ne' he.ne']
  linarith only [hl,h',h'']

end
end Transition.Small
