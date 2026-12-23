import Transition.RootSpec
import Transition.SmallActivityAdjCost
import P8Hardcore.Energy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace Transition
open P8Hardcore Real Finset Filter
open scoped Topology
noncomputable section
open Classical

/-- The derivative extends across zero, where the logarithm alone is singular. -/
theorem hasDerivAt_sq_mul_log_sq (x : ℝ) :
    HasDerivAt (fun s : ℝ => s^2 * log (s^2)) (2*x*(log (x^2)+1)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [show 2*(0:ℝ)*(log (0^2)+1) = 0 by simp, hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun s : ℝ => 2 * (s * log s)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_mul_log.continuousAt (x := (0:ℝ)).const_mul 2).mono_left
        nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := (0:ℝ))] with s hs
    have hs' : s ≠ 0 := hs
    simp only [zero_add, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, sub_zero, smul_eq_mul,
      Real.log_pow, Nat.cast_ofNat]
    field_simp
    <;> ring
  · have hsq : HasDerivAt (fun s : ℝ => s^2) (2*x) x := by
      simpa using (hasDerivAt_id x).pow 2
    convert HasDerivAt.comp (h := fun s : ℝ => s^2) x
      (Real.hasDerivAt_mul_log (pow_ne_zero 2 hx)) hsq using 1
    ring

private theorem hasDerivAt_line (f g : ℝ) :
    HasDerivAt (fun t : ℝ => f + t*g) g 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const g).const_add f

private theorem hasDerivAt_line_sq (f g : ℝ) :
    HasDerivAt (fun t : ℝ => (f + t*g)^2) (2*f*g) 0 := by
  simpa using (hasDerivAt_line f g).pow 2

private theorem hasDerivAt_entropy_line {S : Type*} [Fintype S]
    (μ f g : S → ℝ) (hn : normSq μ f = 1) :
    HasDerivAt (fun t : ℝ =>
      mean μ (fun X => (f X+t*g X)^2 * log ((f X+t*g X)^2)) -
        normSq μ (fun X => f X+t*g X) * log (normSq μ (fun X => f X+t*g X)))
      (2 * mean μ (fun X => g X * (f X * log (f X^2)))) 0 := by
  have hn₀ : normSq μ (fun X => f X + (0:ℝ)*g X) = 1 := by simpa using hn
  have hn' : HasDerivAt (fun t : ℝ => normSq μ (fun X => f X+t*g X))
      (∑ X, μ X*(2*f X*g X)) 0 :=
    HasDerivAt.sum fun X _ => (hasDerivAt_line_sq (f X) (g X)).const_mul (μ X)
  have hlog := (Real.hasDerivAt_mul_log
    (show normSq μ (fun X => f X+(0:ℝ)*g X) ≠ 0 by rw [hn₀]; exact one_ne_zero)).comp 0 hn'
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ X, μ X*((f X+t*g X)^2*log ((f X+t*g X)^2)))
      (∑ X, μ X*((2*f X*(log (f X^2)+1))*g X)) 0 := by
    refine HasDerivAt.sum fun X _ => ?_
    have h := hasDerivAt_sq_mul_log_sq (f X + (0:ℝ)*g X)
    simpa [Function.comp_def] using ((h.comp 0 (hasDerivAt_line (f X) (g X))).const_mul (μ X))
  convert hsum.sub hlog using 1
  rw [hn₀, log_one, zero_add, one_mul, ← sum_sub_distrib]
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun X _ => by ring

set_option maxHeartbeats 1200000 in
private theorem hasDerivAt_energy_line {n : ℕ} (G : Graph n)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) (f g : State G → ℝ) :
    HasDerivAt (fun t : ℝ => birthEnergy G u (fun X => f X+t*g X))
      (2 * mean (hardCore G u) (fun X => g X * negativeGenerator G u f X)) 0 := by
  rw [Amp.mean_idx, generator_integration_by_parts G u hu g f]
  letI : Fintype (State G) := Small.stateFintype G
  let Q (X : State G) (i : Fin n) : ℝ := if h : Available G X i then
    u i * (2*(f (insertState G X i h)-f X)*(g (insertState G X i h)-g X)) else 0
  have hQ : 2 * birthBilinear G u g f = ∑ X, hardCore G u X * ∑ i, Q X i := by
    unfold birthBilinear
    rw [mul_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [mul_left_comm (2:ℝ), mul_sum]
    apply congrArg (hardCore G u X * ·)
    refine sum_congr rfl fun i _ => ?_
    unfold Q
    by_cases hi : Available G X i
    · simp only [dif_pos hi]
      ring
    · simp only [dif_neg hi, mul_zero]
  rw [hQ]
  unfold birthEnergy
  refine HasDerivAt.sum fun X _ => HasDerivAt.const_mul _ (HasDerivAt.sum fun i _ => ?_)
  unfold Q
  by_cases h : Available G X i
  · simp only [dif_pos h]
    let Y := insertState G X i h
    have he (t : ℝ) : f Y+t*g Y-(f X+t*g X) = f Y-f X+t*(g Y-g X) := by ring
    simpa only [show insertState G X i h = Y from rfl, he] using
      (hasDerivAt_line_sq (f Y-f X) (g Y-g X)).const_mul (u i)
  · simpa only [dif_neg h] using (hasDerivAt_const (x := (0:ℝ)) (c := (0:ℝ)))

/-- First variation of the normalized entropy functional at its unconstrained minimum. -/
theorem entropy_euler {n : ℕ} (G : Graph n) {z α : ℝ} (hz : 0 < z)
    (f : State G → ℝ) (hn : normSq (law G z) f = 1)
    (hmin : ∀ h, birthEnergy G (fun _ => z) f - α*entropySq G z f ≤
      birthEnergy G (fun _ => z) h - α*entropySq G z h) (X : State G) :
    negativeGenerator G (fun _ => z) f X = α * f X * log (f X^2) := by
  classical
  let g : State G → ℝ := fun Y => if Y = X then 1 else 0
  let F : ℝ → ℝ := fun t => birthEnergy G (fun _ => z) (fun Y => f Y+t*g Y) -
    α*entropySq G z (fun Y => f Y+t*g Y)
  have hF : IsLocalMin F 0 := (show IsMinOn F Set.univ 0 by
    intro t _
    simpa [F] using hmin (fun Y => f Y+t*g Y)).isLocalMin univ_mem
  have hd := (hasDerivAt_energy_line G (fun _ => z) (fun _ => hz) f g).sub
    ((hasDerivAt_entropy_line (law G z) f g hn).const_mul α)
  have hzero := hF.hasDerivAt_eq_zero (show HasDerivAt F _ 0 from hd)
  rw [show mean (law G z) (fun Y => g Y * negativeGenerator G (fun _ => z) f Y) =
    law G z X * negativeGenerator G (fun _ => z) f X by simp [mean, g, ite_mul],
    show mean (law G z) (fun Y => g Y * (f Y * log (f Y^2))) =
    law G z X * (f X * log (f X^2)) by simp [mean, g, ite_mul]] at hzero
  have hp := hardCore_pos G (fun _ => z) (fun _ => hz) X
  have hfactor : (2*law G z X) *
      (negativeGenerator G (fun _ => z) f X - α*f X*log (f X^2)) = 0 := by
    linear_combination hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by positivity))

/-- On the hard-core state graph, the nonnegative Euler solution is positive. -/
theorem entropy_euler_positive {n : ℕ} (G : Graph n) {z α : ℝ} (hz : 0 < z)
    (f : State G → ℝ) (hn : normSq (law G z) f = 1) (hf : ∀ X, 0 ≤ f X)
    (he : ∀ X, negativeGenerator G (fun _ => z) f X = α*f X*log (f X^2)) :
    ∀ X, 0 < f X := by
  letI : DecidableEq (Fin n) := Classical.decEq _
  have hzero (X : State G) (hX : f X = 0) (i : Fin n) :
      (i ∈ X.val → f (eraseState G X i) = 0) ∧
      (∀ hi : Available G X i, f (insertState G X i hi) = 0) := by
    let T (j : Fin n) := if j ∈ X.val then f (eraseState G X j) else
      if ha : Available G X j then z * f (insertState G X j ha) else 0
    have hT (j : Fin n) : 0 ≤ T j := by
      unfold T
      split_ifs
      · exact hf _
      · exact mul_nonneg hz.le (hf _)
      · exact le_rfl
    have hS : -∑ j, T j = 0 := by
      have h := he X
      rw [negativeGenerator_rates G _ (fun _ => hz), mul_assoc α, hX] at h
      simp only [zero_mul, mul_zero] at h
      rw [← sum_neg_distrib, ← h]
      refine sum_congr rfl fun j _ => ?_
      unfold T
      split_ifs <;> ring
    have hi : T i = 0 := (sum_eq_zero_iff_of_nonneg (fun j _ => hT j)).mp
      (neg_eq_zero.mp hS) i (mem_univ i)
    constructor
    · intro hmem
      simpa [T, hmem] using hi
    · intro ha
      exact (mul_eq_zero.mp (by simpa [T, ha.1, ha] using hi)).resolve_left hz.ne'
  have hreach : ∀ (k : ℕ) (X : State G), X.val.card = k →
      (f X = 0 ↔ f (emptyState G) = 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro X hk
      by_cases hx : X.val.Nonempty
      · obtain ⟨i, hi⟩ := hx
        let Y := eraseState G X i
        have hcard : Y.val.card < k := by
          rw [← hk]
          change (X.val.erase i).card < X.val.card
          exact card_erase_lt_of_mem hi
        have ha : Available G Y i := by
          refine ⟨?_, ?_⟩
          · change i ∉ X.val.erase i
            exact not_mem_erase i X.val
          · change G.IsIndepSet (↑(insert i (X.val.erase i)) : Set (Fin n))
            rw [insert_erase hi]
            exact X.property
        have heq : insertState G Y i ha = X := by
          apply Subtype.ext
          change insert i (X.val.erase i) = X.val
          exact insert_erase hi
        rw [← ih _ hcard Y rfl]
        refine ⟨fun h => (hzero X h i).1 hi, fun h => ?_⟩
        rw [← heq]
        exact (hzero Y h i).2 ha
      · have heq : X = emptyState G := Subtype.ext (not_nonempty_iff_eq_empty.mp hx)
        rw [heq]
  intro X
  refine lt_of_le_of_ne (hf X) (fun hX => ?_)
  have hE := (hreach _ X rfl).mp hX.symm
  have hz' (Y : State G) := (hreach _ Y rfl).mpr hE
  simp [normSq, mean, hz'] at hn

theorem normalized_entropy_minimizer_euler {n : ℕ} (G : Graph n) {z α : ℝ}
    (hz : 0 < z) (f : State G → ℝ) (hn : normSq (law G z) f = 1) (hf : ∀ X, 0 ≤ f X)
    (hmin : ∀ h, birthEnergy G (fun _ => z) f - α*entropySq G z f ≤
      birthEnergy G (fun _ => z) h - α*entropySq G z h) :
    ∀ X, 0 < f X ∧ negativeGenerator G (fun _ => z) f X / f X = α*log (f X^2) := by
  have he := entropy_euler G hz f hn hmin
  have hp := entropy_euler_positive G hz f hn hf he
  intro X
  refine ⟨hp X, (div_eq_iff (hp X).ne').mpr ?_⟩
  rw [he]
  ring

end
end Transition

#print axioms Transition.entropy_euler
#print axioms Transition.normalized_entropy_minimizer_euler
