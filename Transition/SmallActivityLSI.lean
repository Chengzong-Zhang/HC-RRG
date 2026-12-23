import Transition.SmallActivityEntropy
namespace Transition.Small
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000

theorem sqrt_log_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (√x - √y)^2 ≤ mulLog x - x * Real.log y + y - x := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [mulLog,Real.sq_sqrt hy.le]
  have h := mul_le_mul_of_nonneg_left (sqrt_sub_one_sq_le (x / y) (by positivity)) hy.le
  have he : y * (√(x/y) - 1)^2 = (√x - √y)^2 := by
    rw [Real.sqrt_div hx]
    calc
      _ = (√y * (√x / √y - 1))^2 := by rw [mul_pow,Real.sq_sqrt hy.le]
      _ = _ := by rw [mul_sub,mul_one,mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hy).ne']
  rw [he,mulLog,Real.log_div hx'.ne' hy.ne'] at h
  rw [mulLog]
  convert h using 1
  field_simp
  ring

theorem entropy_variance {S : Type} [Fintype S] {p : S → ℝ} (hp : IsProbability p)
    {f : S → ℝ} (hf : ∀ x, 0 ≤ f x) :
    variance p (fun x => √(f x)) ≤ finiteEntropy p f := by
  let m := mean p f
  have h0 : 0 ≤ m := sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hf x)
  rcases h0.eq_or_lt with h|hm
  · have he (x) : p x * f x = 0 := le_antisymm
      ((single_le_sum (f:=fun y => p y * f y) (fun y _ => mul_nonneg (hp.1 y) (hf y))
        (mem_univ x)).trans h.ge) (mul_nonneg (hp.1 x) (hf x))
    have hg : normSq p (fun x => √(f x)) = m := by
      simp only [normSq,Real.sq_sqrt (hf _)]
      rfl
    rw [center_norm hp,hg,← h]
    have hz : finiteEntropy p f = 0 := by
      rw [finiteEntropy,show mean p f = 0 from h.symm]
      simp only [mean,mulLog,Function.comp_apply,← mul_assoc,he,zero_mul,sum_const_zero,sub_zero]
    rw [hz]
    exact sub_le_self _ (sq_nonneg _)
  refine (variance_compare hp _ (√m)).trans ?_
  have h := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (sqrt_log_cost (hf x) hm) (hp.1 x)
  refine h.trans_eq ?_
  simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,← sum_mul,hp.2,
    one_mul,finiteEntropy,mean,Function.comp_apply,mulLog,m]
  ring

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) {z : ℝ}

theorem site_variance_mean (hz : 0 < z) (i : V) (g : State G → ℝ) :
    dirichlet (hardCore G (fun _ => z)) (siteKernel G (fun _ => z) i) g =
      mean (hardCore G (fun _ => z)) (fun X => variance (siteKernel G (fun _ => z) i X) g) := by
  let μ := hardCore G (fun _ => z)
  let K := siteKernel G (fun _ => z) i
  have hk : IsKernel K := ⟨siteKernel_nonneg G _ (fun _ => hz) i,siteKernel_sum G _ (fun _ => hz) i⟩
  have hr : IsReversible μ K := siteKernel_balance G _ i
  have ho : mean μ (fun X => step K g X * (g X - step K g X)) = 0 := by
    refine (site_birth_bilinear G (fun _ => z) (fun _ => hz) i (step K g) g).trans ?_
    rw [sum_eq_zero, zero_div]
    intro X _
    by_cases ha : Available G X i
    · have hf : siteFiber G i (insertState G X i ha) = siteFiber G i X := by
        simp [siteFiber,eraseState_insert,eraseState_of_absent G i X ha.1]
      have hg : step K g (insertState G X i ha) = step K g X := by simp [K,site_step_eq,hf]
      simp [ha,hg]
    · simp [ha]
  have hvar (X) : variance (K X) g =
      step K (fun Y => g Y ^ 2) X - (step K g X)^2 := center_norm ⟨hk.1 X,hk.2 X⟩ g
  change dirichlet μ K g = mean μ (fun X => variance (K X) g)
  have hs := mean_step hk hr (fun Y => g Y ^ 2)
  have hh : dirichlet μ K g + mean μ (fun X => step K g X * (g X - step K g X)) =
      mean μ (fun X => variance (K X) g) := by
    simp only [dirichlet,mean,hvar,mul_sub,sum_sub_distrib]
    unfold mean at hs
    rw [hs,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun X _ => by ring
  rwa [ho,add_zero] at hh

theorem site_entropy (hz : 0 < z) (i : V) {f : State G → ℝ} (hf : ∀ X, 0 ≤ f X) :
    dirichlet (hardCore G (fun _ => z)) (siteKernel G (fun _ => z) i) (fun X => √(f X)) ≤
      localEntropy (hardCore G (fun _ => z)) (siteKernel G (fun _ => z) i) f := by
  rw [site_variance_mean G hz]
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    (entropy_variance (p:=siteKernel G (fun _ => z) i X)
      ⟨siteKernel_nonneg G _ (fun _ => hz) i X,siteKernel_sum G _ (fun _ => hz) i X⟩ hf)
    (hardCore_pos G _ (fun _ => hz) X).le

theorem sum_site_energy (hz : 0 < z) (f : State G → ℝ) :
    (∑ i, dirichlet (hardCore G (fun _ => z)) (siteKernel G (fun _ => z) i) f) =
      birthEnergy G (fun _ => z) f / (1+z) := by
  simp only [dirichlet,site_birth_bilinear G _ (fun _ => hz),← sum_div,birthEnergy,mul_sum]
  rw [sum_comm]
  simp only [pow_two,mul_assoc]

theorem tensor_of_lsi (hz : 0 < z) {C : ℝ} (hc : 0 < C)
    (hlsi : ∀ g, finiteEntropy (hardCore G (fun _ => z)) (fun X => g X ^ 2) ≤
      C * birthEnergy G (fun _ => z) g) : EntropyTensorizes G z (C * (1 + z)) := by
  intro f hf
  let g X := √(f X)
  have he : (fun X => g X ^ 2) = f := funext fun X => Real.sq_sqrt (hf X)
  have h := hlsi g
  rw [he] at h
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [mul_comm (1 + z),← div_le_iff₀ (by positivity : 0 < 1+z),← sum_site_energy G hz]
  exact sum_le_sum fun i _ => site_entropy G hz i hf

end
end
end Transition.Small
