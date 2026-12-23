import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Transition.TreeCavity

open scoped BigOperators

noncomputable section

/-- Occupation probability given a vacant parent, as a function of the odds. -/
def prob (r : ℝ) : ℝ := r / (1 + r)

theorem prob_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ prob r := by
  unfold prob
  positivity

/-- Uniform scalar contraction bound for the hard-core cavity recurrence at
activities at most 95% of the unbounded-degree uniqueness threshold. -/
theorem prob_mul_log_div_le {r z : ℝ} (hr : 0 < r) (hz : 0 < z)
    (hcap : z ≤ (19 / 20) * Real.exp 2) :
    prob r * Real.log (z / r) ≤ 99 / 100 := by
  have hr₁ : 0 < 1 + r := by positivity
  have hp := prob_nonneg hr.le
  have hzlog : Real.log z ≤ 2 - 1 / 20 := by
    calc
      Real.log z ≤ Real.log ((19 / 20) * Real.exp 2) := Real.log_le_log hz hcap
      _ = Real.log (19 / 20) + 2 := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 19 / 20)]
  rw [Real.log_div hz.ne' hr.ne']
  by_cases hs : (1 / 4 : ℝ) ≤ r
  · have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at hl
    have hid : prob r * (1 + r⁻¹) = 1 := by
      unfold prob
      field_simp [hr.ne', hr₁.ne']; ring
    have hprob : (1 / 5 : ℝ) ≤ prob r := by
      unfold prob
      apply (le_div_iff₀ hr₁).mpr
      linarith
    calc
      prob r * (Real.log z - Real.log r) ≤ prob r * (1 + r⁻¹ - 1 / 20) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hp
      _ = 1 - prob r / 20 := by rw [mul_sub, hid, mul_one_div]
      _ ≤ _ := by linarith
  · have hl := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hr)
    rw [Real.log_div (by norm_num : (1 / 4 : ℝ) ≠ 0) hr.ne'] at hl
    have hlog4 : -Real.log (1 / 4 : ℝ) ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      rw [show (1 / 4 : ℝ) = (2 * 2)⁻¹ by norm_num, Real.log_inv,
        Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hprob : prob r ≤ (1 / 5 : ℝ) := by
      unfold prob
      apply (div_le_iff₀ hr₁).mpr
      linarith only [lt_of_not_ge hs]
    have hid : prob r * ((1 / 4) / r) = 1 / (4 * (1 + r)) := by
      unfold prob
      field_simp [hr.ne', hr₁.ne']; ring
    have hden : 1 / (4 * (1 + r)) ≤ (1 / 4 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    calc
      prob r * (Real.log z - Real.log r) ≤ prob r * (3 + (1 / 4) / r) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hp
      _ = prob r * 3 + 1 / (4 * (1 + r)) := by rw [mul_add, hid]
      _ ≤ _ := by linarith

/-- Squared Euclidean norm of the coefficients of a cavity update in the
``arsinh (sqrt odds)`` potential. This statement allows arbitrary branching
and heterogeneous activities in the stated activity interval. -/
theorem cavity_children_square_norm {ι : Type*} (children : Finset ι)
    (r : ι → ℝ) (hr : ∀ i ∈ children, 0 < r i)
    {z : ℝ} (hz : 0 < z) (hcap : z ≤ (19 / 20) * Real.exp 2) :
    let parentOdds := z / ∏ i ∈ children, (1 + r i)
    (∑ i ∈ children, prob parentOdds * prob (r i)) ≤ 99 / 100 := by
  let D := ∏ i ∈ children, (1 + r i)
  let a := z / D
  have hD : 0 < D := Finset.prod_pos fun i hi => by linarith [hr i hi]
  have ha : 0 < a := div_pos hz hD
  have hlog : Real.log (z / a) = ∑ i ∈ children, Real.log (1 + r i) := by
    have he : z / a = D := by
      unfold a
      field_simp [hz.ne', hD.ne']
    rw [he]
    unfold D
    exact Real.log_prod children (fun i => 1 + r i)
      (fun i hi => (by linarith [hr i hi] : 1 + r i ≠ 0))
  have hterm (i) (hi : i ∈ children) : prob (r i) ≤ Real.log (1 + r i) := by
    have hpos : 0 < 1 + r i := by linarith [hr i hi]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have he : prob (r i) = 1 - (1 + r i)⁻¹ := by
      unfold prob
      field_simp [hpos.ne']
    rw [he]
    linarith
  change (∑ i ∈ children, prob a * prob (r i)) ≤ _
  rw [← Finset.mul_sum]
  calc
    _ ≤ prob a * (∑ i ∈ children, Real.log (1 + r i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (prob_nonneg ha.le)
    _ ≤ _ := by rw [← hlog]; exact prob_mul_log_div_le ha hz hcap

/-- Normalized adjacent correlation under the parent-child hard-core law is
a diagonal rescaling of the cavity contraction coefficients. Here `m₀`, `m₁`,
and `m₂` are the successive marginal occupations along a rooted path. -/
theorem correlation_rescaling {q₁ q₂ m₀ m₁ m₂ : ℝ}
    (h₀ : m₀ < 1) (h₁ : m₁ < 1) (h₂ : m₂ < 1)
    (e₁ : m₁ = q₁ * (1 - m₀)) (e₂ : m₂ = q₂ * (1 - m₁)) :
    q₂ ^ 2 * (m₁ * (1 - m₁)) / (m₂ * (1 - m₂)) =
      ((1 - m₀) * (1 - m₁)) / ((1 - m₁) * (1 - m₂)) * (q₁ * q₂) := by
  by_cases hq : q₂ = 0
  · simp [hq]
  have d₀ := (sub_pos.mpr h₀).ne'
  have d₁ := (sub_pos.mpr h₁).ne'
  have d₂ := (sub_pos.mpr h₂).ne'
  have hm₂ : m₂ ≠ 0 := by rw [e₂]; exact mul_ne_zero hq d₁
  field_simp [d₀, d₁, d₂, hm₂]
  rw [e₂, e₁]
  ring

/-- A collection of local squared coefficient bounds yields the same
squared operator norm bound for the shift from each parent to its children. -/
theorem parentShift_square_bound {V : Type*} [Fintype V] [DecidableEq V]
    (parent : V → Option V) (w x : V → ℝ) {ρ : ℝ}
    (hrow : ∀ j, (∑ i, if parent i = some j then (w i)^2 else 0) ≤ ρ) :
    (∑ i, (match parent i with | none => 0 | some j => w i * x j)^2) ≤
      ρ * ∑ j, (x j)^2 := by
  have he (i : V) : (match parent i with | none => 0 | some j => w i * x j)^2 =
      ∑ j, if parent i = some j then (w i)^2 * (x j)^2 else 0 := by
    cases h : parent i with
    | none => simp
    | some j => simp [mul_pow]
  simp only [he]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hterm (i : V) : (if parent i = some j then (w i)^2 * (x j)^2 else 0) =
      (if parent i = some j then (w i)^2 else 0) * (x j)^2 := by
    split <;> simp
  simp only [hterm, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)

/-- The residual of a (99/100) squared-norm contraction is coercive. -/
theorem shift_residual_lower_bound {V : Type*} [Fintype V] (u v : V → ℝ)
    (hv : (∑ i, (v i)^2) ≤ (99 / 100) * ∑ i, (u i)^2) :
    (1 / 40000) * (∑ i, (u i)^2) ≤ ∑ i, (u i - v i)^2 := by
  let a : ℝ := 199 / 200
  have h (i : V) : (1 - a) * (u i)^2 + (1 - 1 / a) * (v i)^2 ≤ (u i - v i)^2 := by
    have hs := sq_nonneg (a * u i - v i)
    norm_num [a] at hs ⊢
    nlinarith only [hs]
  have hsum : (1 - a) * (∑ i, (u i)^2) + (1 - 1 / a) * (∑ i, (v i)^2) ≤
      ∑ i, (u i - v i)^2 := by
    simpa only [Finset.mul_sum, ← Finset.sum_add_distrib] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  have hu : 0 ≤ ∑ i, (u i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  norm_num [a] at hv hsum ⊢
  linarith only [hv, hsum, hu]

end

end Transition.TreeCavity

#print axioms Transition.TreeCavity.cavity_children_square_norm
#print axioms Transition.TreeCavity.correlation_rescaling
#print axioms Transition.TreeCavity.parentShift_square_bound
#print axioms Transition.TreeCavity.shift_residual_lower_bound
