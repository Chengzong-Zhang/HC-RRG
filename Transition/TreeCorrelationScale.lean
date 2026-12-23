import Transition.TreeCavityContraction
import Mathlib.Data.Real.Sqrt

namespace Transition.TreeCavity

noncomputable section

/-- Normalized regression coefficient along a parent-child edge, including
the case where either site is pinned vacant. The sign of regression is
negative; the two nonnegative amplitudes are identified here. -/
theorem child_regression_amplitude {q₁ q₂ m₀ m₁ m₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (h₀ : m₀ < 1) (h₁ : m₁ < 1) (h₂ : m₂ < 1)
    (e₁ : m₁ = q₁ * (1 - m₀)) (e₂ : m₂ = q₂ * (1 - m₁)) :
    q₂ * Real.sqrt (m₁ * (1 - m₁)) / Real.sqrt (m₂ * (1 - m₂)) =
      Real.sqrt (q₁ * q₂) * Real.sqrt ((1 - m₀) * (1 - m₁)) /
        Real.sqrt ((1 - m₁) * (1 - m₂)) := by
  have hm₁ : 0 ≤ m₁ := e₁.symm ▸ mul_nonneg hq₁ (sub_pos.mpr h₀).le
  have hm₂ : 0 ≤ m₂ := e₂.symm ▸ mul_nonneg hq₂ (sub_pos.mpr h₁).le
  let l := q₂ * Real.sqrt (m₁ * (1 - m₁)) / Real.sqrt (m₂ * (1 - m₂))
  let r := Real.sqrt (q₁ * q₂) * Real.sqrt ((1 - m₀) * (1 - m₁)) /
    Real.sqrt ((1 - m₁) * (1 - m₂))
  have hl : 0 ≤ l := by unfold l; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have he : l^2 = r^2 := by
    have d₀ := (sub_pos.mpr h₀).le
    have d₁ := (sub_pos.mpr h₁).le
    have d₂ := (sub_pos.mpr h₂).le
    simp only [l, r, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm₁ d₁),
      Real.sq_sqrt (mul_nonneg hm₂ d₂), Real.sq_sqrt (mul_nonneg hq₁ hq₂),
      Real.sq_sqrt (mul_nonneg d₀ d₁), Real.sq_sqrt (mul_nonneg d₁ d₂)]
    rw [correlation_rescaling h₀ h₁ h₂ e₁ e₂]
    ring
  exact (sq_eq_sq₀ hl hr).mp he

/-- Uniform lower bound on the similarity weights comparing normalized
correlation to cavity-message coordinates. -/
theorem similarity_weight_mem_Icc {a m₀ m₁ : ℝ} (ha : 0 ≤ a)
    (h₀ : 0 ≤ m₀ ∧ m₀ ≤ a / (1 + a)) (h₁ : 0 ≤ m₁ ∧ m₁ ≤ a / (1 + a)) :
    (1 / (1 + a)^2) ≤ (1 - m₀) * (1 - m₁) ∧ (1 - m₀) * (1 - m₁) ≤ 1 := by
  have hbase : 0 < 1 + a := by linarith
  have h (m : ℝ) (hm : m ≤ a / (1 + a)) : 1 / (1 + a) ≤ 1 - m := by
    apply (div_le_iff₀ hbase).mpr
    have h' := (le_div_iff₀ hbase).mp hm
    nlinarith only [h']
  have hleft := h m₀ h₀.2
  have hright := h m₁ h₁.2
  have hdiv : 0 ≤ 1 / (1 + a) := by positivity
  constructor
  · calc
      _ = (1 / (1 + a))^2 := by rw [div_pow, one_pow]
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul hleft hright hdiv (hdiv.trans hleft)
  · exact (mul_le_of_le_one_left (hdiv.trans hright) (sub_le_self _ h₀.1)).trans
      (sub_le_self _ h₁.1)

/-- Zero activities and zero child odds are permitted after arbitrary pins. -/
theorem cavity_children_square_bound_nonneg {ι : Type*} (children : Finset ι)
    (r : ι → ℝ) (hr : ∀ i ∈ children, 0 ≤ r i)
    {z : ℝ} (hz : 0 ≤ z) (hcap : z ≤ (19 / 20) * Real.exp 2) :
    let a := z / ∏ i ∈ children, (1 + r i)
    (∑ i ∈ children, prob a * prob (r i)) ≤ 99 / 100 := by
  by_cases hz₀ : z = 0
  · norm_num [hz₀, prob]
  have hzpos := lt_of_le_of_ne hz (Ne.symm hz₀)
  let D := ∏ i ∈ children, (1 + r i)
  let a := z / D
  have hD : 0 < D := Finset.prod_pos fun i hi => by linarith [hr i hi]
  have ha : 0 < a := div_pos hzpos hD
  have he : z / a = D := by
    unfold a
    field_simp [hz₀, hD.ne']
  have hterm (i) (hi : i ∈ children) : prob (r i) ≤ Real.log (1 + r i) := by
    have hpos : 0 < 1 + r i := by linarith [hr i hi]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have he' : prob (r i) = 1 - (1 + r i)⁻¹ := by
      unfold prob
      field_simp [hpos.ne']
    linarith only [h, he']
  have hsum : (∑ i ∈ children, Real.log (1 + r i)) = Real.log (z / a) := by
    rw [he]
    exact (Real.log_prod children (fun i => 1 + r i)
      (fun i hi => (by linarith [hr i hi] : 1 + r i ≠ 0))).symm
  change (∑ i ∈ children, prob a * prob (r i)) ≤ _
  rw [← Finset.mul_sum]
  calc
    _ ≤ prob a * (∑ i ∈ children, Real.log (1 + r i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (prob_nonneg ha.le)
    _ ≤ _ := by rw [hsum]; exact prob_mul_log_div_le ha hzpos hcap

/-- The cavity recurrence gives the exact row bound needed by the
degree-independent parent-innovation method. -/
theorem parentShift_cavity_square_bound {V : Type*} [Fintype V] [DecidableEq V]
    (parent : V → Option V) (w r z : V → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ (19 / 20) * Real.exp 2)
    (hrec : ∀ j, r j = z j / ∏ i ∈ Finset.univ.filter (fun i => parent i = some j), (1 + r i))
    (hw : ∀ i j, parent i = some j → w i = -Real.sqrt (prob (r j) * prob (r i))) :
    ∀ j, (∑ i, if parent i = some j then (w i)^2 else 0) ≤ 99 / 100 := by
  intro j
  rw [← Finset.sum_filter]
  let children := Finset.univ.filter fun i => parent i = some j
  have he (i : V) (hi : i ∈ children) : (w i)^2 = prob (r j) * prob (r i) := by
    rw [hw i j (Finset.mem_filter.mp hi).2, neg_sq, Real.sq_sqrt]
    exact mul_nonneg (prob_nonneg (hr j)) (prob_nonneg (hr i))
  calc
    _ = ∑ i ∈ children, prob (r j) * prob (r i) := Finset.sum_congr rfl he
    _ ≤ _ := by
      rw [congrArg prob (hrec j)]
      exact cavity_children_square_bound_nonneg children r (fun i _ => hr i) (hz j).1 (hz j).2

end

end Transition.TreeCavity

#print axioms Transition.TreeCavity.child_regression_amplitude
#print axioms Transition.TreeCavity.similarity_weight_mem_Icc
#print axioms Transition.TreeCavity.parentShift_cavity_square_bound
