import Transition.SmallActivityVariance
/- Adapted from P8Hardcore.Entropy and WarmStart for the R2 clock. -/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

namespace Transition.Small
open P8Hardcore
noncomputable section
open Classical

def mulLog (x : ℝ) : ℝ := x * Real.log x

variable {S : Type*} [Fintype S]

def finiteEntropy (μ f : S → ℝ) : ℝ := mean μ (mulLog ∘ f) - mulLog (mean μ f)

/-- Expected entropy inside the fibers of the single-site conditional law. -/
def localEntropy (μ : S → ℝ) (K : S → S → ℝ) (f : S → ℝ) : ℝ :=
  mean μ fun x => step K (mulLog ∘ f) x - mulLog (step K f x)

theorem localEntropy_drop {μ : S → ℝ} {K : S → S → ℝ} (hK : IsKernel K)
    (hrev : IsReversible μ K) (f : S → ℝ) :
    localEntropy μ K f = finiteEntropy μ f - finiteEntropy μ (step K f) := by
  have hsub : localEntropy μ K f =
      mean μ (step K (mulLog ∘ f)) - mean μ (mulLog ∘ step K f) := by
    simp only [localEntropy, mean, mul_sub, Finset.sum_sub_distrib, Function.comp_apply]
  rw [hsub, mean_step hK hrev, finiteEntropy, finiteEntropy, mean_step hK hrev]
  ring

theorem sqrt_sub_one_sq_le (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x - 1)^2 ≤ mulLog x + 1 - x := by
  rcases hx.eq_or_lt with rfl | hp
  · norm_num [mulLog]
  · have hs := Real.sq_sqrt hp.le
    have hl := Real.one_sub_inv_le_log_of_pos (Real.sqrt_pos_of_pos hp)
    rw [Real.log_sqrt hp.le] at hl
    have hm := mul_le_mul_of_nonneg_right hl hp.le
    have he : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
      calc
        _ = (Real.sqrt x)^2 * (Real.sqrt x)⁻¹ := by rw [hs]
        _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos_of_pos hp).ne', mul_one]
    rw [sub_mul, one_mul, mul_comm (Real.sqrt x)⁻¹ x, he] at hm
    simp only [mulLog]
    nlinarith only [hm, hs]

/-- A finite entropy-to-TV bound. This version uses squared differences of
square roots, which gives a sufficient constant for mixing-time estimates. -/
theorem tv_le_sqrt_entropy {μ : S → ℝ} (hμ : IsProbability μ) (f : S → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hm : mean μ f = 1) :
    totalVariation (fun x => μ x * f x) μ ≤ Real.sqrt (finiteEntropy μ f) := by
  let a (x : S) := Real.sqrt (f x) - 1
  let b (x : S) := Real.sqrt (f x) + 1
  have ha : (∑ x, μ x * (a x)^2) ≤ finiteEntropy μ f := by
    calc
      _ ≤ ∑ x, μ x * (mulLog (f x) + 1 - f x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sqrt_sub_one_sq_le _ (hf x)) (hμ.1 x)
      _ = _ := by
        simp only [finiteEntropy, mean, hm, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, hμ.2, show ∑ x, μ x * f x = 1 from hm, mulLog,
          Function.comp_apply, Real.log_one]
        ring
  have hb : (∑ x, μ x * (b x)^2) ≤ 4 := by
    calc
      _ ≤ ∑ x, μ x * (2 * f x + 2) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
        dsimp [b]
        nlinarith [sq_nonneg (Real.sqrt (f x) - 1), Real.sq_sqrt (hf x)]
      _ = 2 * (∑ x, μ x * f x) + (∑ x, μ x) * 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [show ∑ x, μ x * f x = 1 from hm, hμ.2]; norm_num
  have heq (x : S) : |μ x * f x - μ x| =
      (Real.sqrt (μ x) * |a x|) * (Real.sqrt (μ x) * b x) := by
    rw [show μ x * f x - μ x = μ x * (a x * b x) by
      dsimp [a, b]
      nlinarith [congrArg (μ x * ·) (Real.sq_sqrt (hf x))]]
    have hb' : 0 ≤ b x := by dsimp [b]; positivity
    simp only [abs_mul, abs_of_nonneg (hμ.1 x), abs_of_nonneg hb']
    calc
      _ = (Real.sqrt (μ x))^2 * (|a x| * b x) := by rw [Real.sq_sqrt (hμ.1 x)]
      _ = _ := by ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (μ x) * |a x|) (fun x => Real.sqrt (μ x) * b x)
  simp only [mul_pow, Real.sq_sqrt (hμ.1 _), sq_abs, ← heq] at hc
  have hs : 0 ≤ ∑ x, μ x * (a x)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _)
  have hb0 : 0 ≤ ∑ x, μ x * (b x)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _)
  have hh := hc.trans (mul_le_mul ha hb hb0 (hs.trans ha))
  unfold totalVariation
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hh]

variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)

def EntropyTensorizes (lam C : ℝ) : Prop :=
  let μ := hardCore G (fun _ => lam)
  ∀ f : State G → ℝ, (∀ X, 0 ≤ f X) →
    finiteEntropy μ f ≤ C * ∑ i, localEntropy μ (siteKernel G (fun _ => lam) i) f

theorem heatBath_entropy_step (lam : ℝ) (hl : 0 < lam) (C : ℝ) (hC : 0 < C)
    (hT : EntropyTensorizes G lam C) (f : State G → ℝ) (hf : ∀ X, 0 ≤ f X) :
    finiteEntropy (hardCore G fun _ => lam) (step (heatBath G lam) f) ≤
      (1 - (C * (Fintype.card V : ℝ))⁻¹) * finiteEntropy (hardCore G fun _ => lam) f := by
  let μ := hardCore G (fun _ => lam)
  let P := heatBath G lam
  let K := fun i => siteKernel G (fun _ => lam) i
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by
    change 0 < (Fintype.card V : ℝ)
    exact_mod_cast (Fintype.card_pos (α := V))
  have hP : IsKernel P := ⟨heatBath_nonneg G lam hl, heatBath_sum G lam hl⟩
  have hPK (i : V) : IsKernel (K i) :=
    ⟨siteKernel_nonneg G _ (fun _ => hl) i, siteKernel_sum G _ (fun _ => hl) i⟩
  have hj (X : State G) : mulLog (step P f X) ≤ (∑ i, mulLog (step (K i) f X)) / N := by
    have hjensen := Real.convexOn_mul_log.map_sum_le
      (t := (Finset.univ : Finset V)) (w := fun _ => N⁻¹) (p := fun i => step (K i) f X)
      (fun _ _ => inv_nonneg.mpr hN.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, N, hN.ne'])
      (fun i _ => Finset.sum_nonneg fun Y _ => mul_nonneg ((hPK i).1 X Y) (hf Y))
    rw [heatBath_step_eq G lam hl]
    simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul, mulLog] using hjensen
  have havg :
      mean μ (mulLog ∘ step P f) ≤ (∑ i, mean μ (mulLog ∘ step (K i) f)) / N := by
    calc
      _ ≤ ∑ X, μ X * ((∑ i, mulLog (step (K i) f X)) / N) :=
        Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hj X)
          (hardCore_pos G _ (fun _ => hl) X).le
      _ = _ := by
        simp only [mean, Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
  have hd (i : V) : mean μ (mulLog ∘ step (K i) f) =
      mean μ (mulLog ∘ f) - localEntropy μ (K i) f := by
    rw [localEntropy_drop (hPK i) (siteKernel_balance G _ i), finiteEntropy, finiteEntropy,
      mean_step (hPK i) (siteKernel_balance G _ i)]
    ring
  have havg' : finiteEntropy μ (step P f) ≤ finiteEntropy μ f -
      (∑ i, localEntropy μ (K i) f) / N := by
    rw [finiteEntropy, mean_step hP (heatBath_balance G lam hl)]
    simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
    change mean μ (mulLog ∘ step P f) ≤ (N * mean μ (mulLog ∘ f) - _) / N at havg
    rw [sub_div, mul_comm N, mul_div_cancel_right₀ _ hN.ne'] at havg
    unfold finiteEntropy
    linarith
  have hb := (div_le_iff₀ hC).2 (by simpa only [mul_comm C] using hT f hf)
  calc
    _ ≤ finiteEntropy μ f - (∑ i, localEntropy μ (K i) f) / N := havg'
    _ ≤ finiteEntropy μ f - (finiteEntropy μ f / C) / N :=
      sub_le_sub_left (div_le_div_of_nonneg_right hb hN.le) _
    _ = _ := by rw [div_div, div_eq_inv_mul, sub_mul, one_mul]

private theorem evolve_density_plain {μ : S → ℝ} {P : S → S → ℝ}
    (hrev : IsReversible μ P) (f : S → ℝ) :
    evolve P (fun x => μ x * f x) = fun y => μ y * step P f y := by
  funext y
  simp only [evolve, step, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (μ x * P x y) * f x := by ring
    _ = _ := by rw [hrev x y, mul_assoc]

theorem heatBath_entropy_tv_iterate (lam : ℝ) (hl : 0 < lam) (C : ℝ) (hC : 1 ≤ C)
    (hT : EntropyTensorizes G lam C) (f : State G → ℝ) (hf : ∀ X, 0 ≤ f X)
    (hm : mean (hardCore G fun _ => lam) f = 1) (t : ℕ) :
    totalVariation ((evolve (heatBath G lam))^[t] (fun X => hardCore G (fun _ => lam) X * f X))
      (hardCore G fun _ => lam) ≤
      Real.sqrt ((1 - (C * (Fintype.card V : ℝ))⁻¹)^t *
        finiteEntropy (hardCore G fun _ => lam) f) := by
  let μ := hardCore G (fun _ => lam)
  let P := heatBath G lam
  let ρ := 1 - (C * (Fintype.card V : ℝ))⁻¹
  have hP : IsKernel P := ⟨heatBath_nonneg G lam hl, heatBath_sum G lam hl⟩
  have hr : IsReversible μ P := heatBath_balance G lam hl
  have hμ : IsProbability μ :=
    ⟨fun X => (hardCore_pos G _ (fun _ => hl) X).le, hardCore_sum G _ (fun _ => hl.le)⟩
  have hN : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  have hCN : (1 : ℝ) ≤ C * Fintype.card V := by
    simpa only [one_mul] using mul_le_mul hC hN zero_le_one (by linarith : 0 ≤ C)
  have hρ : 0 ≤ ρ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hCN)
  let g (s : ℕ) := (step P)^[s] f
  have hg (s : ℕ) : (∀ X, 0 ≤ g s X) ∧ mean μ (g s) = 1 := by
    induction s with
    | zero => exact ⟨hf, hm⟩
    | succ s ih =>
      change (∀ X, 0 ≤ (step P)^[s + 1] f X) ∧ mean μ ((step P)^[s + 1] f) = 1
      rw [Function.iterate_succ_apply', mean_step hP hr]
      exact ⟨fun X => Finset.sum_nonneg fun Y _ => mul_nonneg (hP.1 X Y) (ih.1 Y), ih.2⟩
  have hd (s : ℕ) :
      (evolve P)^[s] (fun X => μ X * f X) = fun X => μ X * g s X := by
    induction s with
    | zero => rfl
    | succ s ih =>
      change (evolve P)^[s + 1] (fun X => μ X * f X) =
        fun X => μ X * (step P)^[s + 1] f X
      rw [Function.iterate_succ_apply', ih, evolve_density_plain hr, Function.iterate_succ_apply']
  have hEnt (s : ℕ) : finiteEntropy μ (g s) ≤ ρ^s * finiteEntropy μ f := by
    induction s with
    | zero => simp [g]
    | succ s ih =>
      change finiteEntropy μ ((step P)^[s + 1] f) ≤ _
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (heatBath_entropy_step G lam hl C (by linarith) hT (g s) (hg s).1).trans
        (mul_le_mul_of_nonneg_left ih hρ)
  change totalVariation ((evolve P)^[t] (fun X => μ X * f X)) μ ≤ _
  rw [hd]
  exact (tv_le_sqrt_entropy hμ (g t) (hg t).1 (hg t).2).trans (Real.sqrt_le_sqrt (hEnt t))

/-- Entropy tensorization and a uniform bound on initial relative entropy
give a near-linear worst-start mixing-time bound. -/
theorem heatBath_near_linear_of_tensorization (lam : ℝ) (hl : 0 < lam)
    (C B : ℝ) (hC : 1 ≤ C) (hB : 1 ≤ B) (hT : EntropyTensorizes G lam C)
    (hinit : ∀ X, Real.log ((hardCore G (fun _ => lam) X)⁻¹) ≤
      B * (Fintype.card V : ℝ))
    (ε : ℝ) (he : 0 < ε) (he₂ : ε ≤ 1 / 2) :
    MixesBy G lam ε (C * (2 * B + 5) * (Fintype.card V : ℝ) *
      Real.log ((Fintype.card V : ℝ) / ε)) := by
  let μ := hardCore G (fun _ => lam)
  let P := heatBath G lam
  let N : ℝ := Fintype.card V
  let L := Real.log (N / ε)
  let H := C * N
  let t := ⌈H * (B + 3 * L)⌉₊
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card V
    exact_mod_cast (Fintype.card_pos (α := V))
  have hn : 0 < N := by linarith
  have hH : 1 ≤ H := by
    simpa only [one_mul, H] using mul_le_mul hC hN zero_le_one (by linarith : 0 ≤ C)
  have hHp : 0 < H := by linarith
  have hL : 1 / 2 ≤ L := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have htwo : (2 : ℝ) ≤ N / ε := (le_div_iff₀ he).2 (by linarith)
    have hcomp := Real.log_le_log (by norm_num : (0 : ℝ) < 2) htwo
    change 1 / 2 ≤ Real.log (N / ε)
    norm_num at hlog
    linarith
  have ht : H * (B + 3 * L) ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : (t : ℝ) ≤ H * (B + 3 * L) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ H * (B + 3 * L))).le
  have hbudget : (t : ℝ) ≤ C * (2 * B + 5) * N * L := by
    have hh : 1 ≤ 2 * (H * L) := by nlinarith
    have hbL : B ≤ 2 * B * L := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hbL hHp.le
    dsimp only [H] at *
    nlinarith only [ht', hh, hprod]
  have hLε : Real.log (1 / ε) ≤ L :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hN he.le)
  have hθ : B + 3 * L ≤ (t : ℝ) * H⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hHp).2 (by simpa only [mul_comm H] using ht)
  let ρ := 1 - H⁻¹
  have hρ : 0 ≤ ρ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hH)
  have hpow : ρ^t ≤ Real.exp (-(t : ℝ) * H⁻¹) := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hρ (by dsimp [ρ]; linarith [Real.add_one_le_exp (-H⁻¹)]) _
  have hbnd : ρ^t * (B * N) ≤ ε^2 := by
    have hN' : N ≤ Real.exp L := by
      rw [show Real.exp L = N / ε from Real.exp_log (div_pos hn he)]
      exact le_div_self hn.le he (by linarith)
    have hBe : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
    calc
      _ ≤ Real.exp (-(t : ℝ) * H⁻¹) * Real.exp (B + L) := by
        rw [Real.exp_add]
        exact mul_le_mul hpow (mul_le_mul hBe hN' hn.le (Real.exp_nonneg _)) (by positivity)
          (Real.exp_nonneg _)
      _ ≤ Real.exp (-2 * Real.log (1 / ε)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [show -2 * Real.log (1 / ε) = (2 : ℕ) * Real.log ε by
          rw [one_div, Real.log_inv]; push_cast; ring, Real.exp_nat_mul, Real.exp_log he]
  refine ⟨t, hbudget, fun X => ?_⟩
  have hX : 0 < μ X := hardCore_pos G _ (fun _ => hl) X
  let f (Y : State G) : ℝ := if X = Y then (μ X)⁻¹ else 0
  have hf (Y : State G) : 0 ≤ f Y := by dsimp [f]; split <;> positivity
  have hd : (fun Y => μ Y * f Y) = pointMass X := by
    funext Y
    by_cases heq : X = Y
    · subst Y
      simp [f, pointMass, hX.ne']
    · simp [f, pointMass, heq]
  have hm : mean μ f = 1 := by
    change (∑ Y, (fun Z => μ Z * f Z) Y) = 1
    rw [hd]
    exact (probability_pointMass X).2
  have hEnt : finiteEntropy μ f = Real.log ((μ X)⁻¹) := by
    rw [finiteEntropy, hm]
    simp only [mean, Function.comp_apply, mulLog, Real.log_one, mul_zero, sub_zero]
    rw [Finset.sum_eq_single X _ (fun hx => (hx (Finset.mem_univ X)).elim)]
    · simp only [f, if_true]
      rw [← mul_assoc, mul_inv_cancel₀ hX.ne', one_mul]
    · intro Y _ hn'
      simp [f, Ne.symm hn']
  have htv := heatBath_entropy_tv_iterate G lam hl C hC hT f hf hm t
  change totalVariation ((evolve P)^[t] (fun Y => μ Y * f Y)) μ ≤ _ at htv
  rw [hd] at htv
  refine htv.trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨he.le, ?_⟩
  change ρ^t * finiteEntropy μ f ≤ ε^2
  rw [hEnt]
  exact (mul_le_mul_of_nonneg_left (hinit X) (pow_nonneg hρ _)).trans hbnd

omit [Nonempty V] in
theorem partition_le_power (lam : ℝ) (hl : 0 ≤ lam) :
    partition G (fun _ => lam) ≤ (1+lam)^Fintype.card V := by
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
    _ = (1 + lam)^Fintype.card V := by
      rw [← Finset.powerset_univ, ← Finset.prod_one_add]
      simp [term]

end
end Transition.Small
