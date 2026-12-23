import Transition.BarrierRate
import Transition.UpperGap

/- Local reuse of Reduction, EntropyConstants and ExchangeMixing in the
   archived project. The kernel time conclusion here is the R2 Hit. -/
namespace Transition.BarrierKernel
open Classical P8Hardcore Real
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
omit [Nonempty V] in
theorem site_step_idempotent (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (v : V) (f : State G → ℝ) (X : State G) :
    step (siteKernel G u v) (step (siteKernel G u v) f) X = step (siteKernel G u v) f X := by
  have hc (Y : State G) (hY : Y ∈ siteFiber G v X) :
      step (siteKernel G u v) f Y = step (siteKernel G u v) f X := by
    have h : eraseState G Y v = eraseState G X v := (Finset.mem_filter.mp hY).2
    simp [site_step_eq, siteFiber, h]
  calc
    _ = ∑ Y, siteKernel G u v X Y * step (siteKernel G u v) f X := by
      apply Finset.sum_congr rfl
      intro Y _
      by_cases hY : Y ∈ siteFiber G v X
      · rw [hc Y hY]
      · simp [siteKernel, hY]
    _ = _ := by rw [← Finset.sum_mul, siteKernel_sum G u hu, one_mul]

theorem heatBath_operator (lam : ℝ) (hl : 0 < lam) (f : State G → ℝ) :
    normSq (hardCore G fun _ => lam) (step (heatBath G lam) f) ≤
      mean (hardCore G fun _ => lam) (fun x => f x * step (heatBath G lam) f x) := by
  let μ := hardCore G (fun _ => lam)
  let K := fun v => siteKernel G (fun _ => lam) v
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by
    change 0 < (Fintype.card V : ℝ)
    exact_mod_cast (Fintype.card_pos (α := V))
  have hj (X : State G) : (step (heatBath G lam) f X)^2 ≤
      (∑ v, (step (K v) f X)^2) / N := by
    rw [heatBath_step_eq G lam hl, div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hN)).2
    have h : (∑ v : V, step (K v) f X)^2 ≤ N * ∑ v, (step (K v) f X)^2 := by
      simpa [N, Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V => (1 : ℝ)) (fun v => step (K v) f X))
    convert h using 1
    field_simp
    ring
  have hp (v : V) : normSq μ (step (K v) f) =
      mean μ (fun x => f x * step (K v) f x) := by
    calc
      _ = mean μ (fun x => step (K v) f x * step (K v) f x) := by simp [normSq, pow_two]
      _ = mean μ (fun x => f x * step (K v) (step (K v) f) x) :=
        (inner_step_swap (siteKernel_balance G _ v) f (step (K v) f)).symm
      _ = _ := by simp only [K, site_step_idempotent G _ (fun _ => hl)]
  calc
    _ ≤ ∑ X, μ X * ((∑ v, (step (K v) f X)^2) / N) :=
      Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hj X) (hardCore_pos G _ (fun _ => hl) X).le
    _ = (∑ v, normSq μ (step (K v) f)) / N := by
      simp only [normSq, mean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hp, mean, heatBath_step_eq G lam hl, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]

omit [Nonempty V] in
theorem partition_le_independent_product {lam : ℝ} (hl : 0 ≤ lam) :
    partition G (fun _ => lam) ≤ (1 + lam)^Fintype.card V := by
  let term : Finset V → ℝ := fun X => ∏ _v ∈ X, lam
  have hsum : partition G (fun _ => lam) =
      ∑ X ∈ Finset.univ.filter (fun X : Finset V => G.IsIndepSet (X : Set V)), term X := by
    simpa only [Finset.subtype_univ, partition, weight] using
      Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (p := fun X : Finset V => G.IsIndepSet (X : Set V)) term
  rw [hsum]
  calc
    _ ≤ ∑ X : Finset V, term X :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun X _ _ => Finset.prod_nonneg fun _ _ => hl)
    _ = _ := by
      rw [← Finset.powerset_univ, ← Finset.prod_one_add]
      simp [term]

variable {S : Type} [Fintype S]
theorem kernelMixesBy_of_gapAtLeast {μ : S → ℝ} {P : S → S → ℝ}
    (hμ : IsProbability μ) (hP : IsKernel P) (hrev : IsReversible μ P)
    {γ Z : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hZ : 1 ≤ Z)
    (hmin : ∀ x, 1 / Z ≤ μ x)
    (hoperator : ∀ f, normSq μ (step P f) ≤ mean μ (fun x => f x * step P f x))
    (hgap : ∀ f, γ * variance μ f ≤ dirichlet μ P f) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∃ t : ℕ, (t:ℝ) ≤ 4 / γ * (Real.log Z + Real.log (1 / ε)) ∧ Hit μ P ε t := by
  let A := Real.log Z
  let B := Real.log (1 / ε)
  let t := ⌈(A + 2 * B) / γ⌉₊
  have hZ₀ := zero_lt_one.trans_le hZ
  have hA : 0 ≤ A := Real.log_nonneg hZ
  have hb : 2 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hB : 1 / 2 ≤ B := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) hb)
  have hs : 0 ≤ A + 2 * B := by linarith only [hB, hA]
  have ht : (t : ℝ) ≤ 4 / γ * (A + B) := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs hγ.le)
    change (t : ℝ) < (A + 2 * B) / γ + 1 at h
    refine h.le.trans ?_
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hγ).mpr
    rw [add_mul, div_mul_cancel₀ _ hγ.ne', one_mul]
    linarith only [hA, hB, hγ₁]
  refine ⟨t, ht, fun x => ?_⟩
  have hpos (y : S) : 0 < μ y := (div_pos zero_lt_one hZ₀).trans_le (hmin y)
  have hdom (y : S) : pointMass x y ≤ Z * μ y := by
    have h := (div_le_iff₀ hZ₀).mp (hmin y)
    unfold pointMass
    split
    · rwa [mul_comm]
    · exact mul_nonneg hZ₀.le (hμ.1 y)
  obtain ⟨f, hf, hmean, hsq⟩ := warm_density hμ (probability_pointMass x) hpos hdom
  rw [funext hf]
  refine (tv_iterate_of_poincare hμ hP hrev hγ₁ hoperator hgap f hmean t).trans ?_
  have hpow : (1 - γ)^t ≤ Real.exp (-((t : ℝ) * γ)) := by
    rw [show -((t : ℝ) * γ) = (t : ℝ) * (-γ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hγ₁) (Real.one_sub_le_exp_neg _) _
  have htime : A + 2 * B ≤ (t : ℝ) * γ :=
    (div_le_iff₀ hγ).mp (Nat.le_ceil ((A + 2 * B) / γ))
  have he : Real.exp (-(A + 2 * B)) * Z = ε^2 := by
    rw [neg_add, Real.exp_add, show -(2 * B) = (2 : ℕ) * (-B) by push_cast; ring, Real.exp_nat_mul]
    dsimp only [A, B]
    rw [Real.exp_neg, Real.exp_neg, Real.exp_log hZ₀, Real.exp_log (by positivity : 0 < 1 / ε)]
    field_simp [hZ₀.ne', hε.ne']
  have hbound : (1 - γ)^t * normSq μ f ≤ ε^2 := by
    calc
      _ ≤ (1 - γ)^t * Z := mul_le_mul_of_nonneg_left (hsq.trans (sub_le_self _ zero_le_one))
        (pow_nonneg (sub_nonneg.mpr hγ₁) _)
      _ ≤ Real.exp (-(A + 2 * B)) * Z := mul_le_mul_of_nonneg_right
        (hpow.trans (Real.exp_le_exp.mpr (neg_le_neg htime))) hZ₀.le
      _ = _ := he
  have h := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq hε.le] at h
  linarith only [h, hε]

end
end Transition.BarrierKernel

