import Transition.TreeLeafForestVariance
import Transition.SmallActivityGap

namespace Transition.Local

open Classical P8Hardcore

noncomputable section

/-- The constant in the leaf-removal theorem depends only on the activity
cap. Zero fields, corresponding to sites removed by pinnings, are allowed. -/
theorem forest_poincare_uniform {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V], ∀ G : SimpleGraph V, G.IsAcyclic →
      ∀ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ a) → ∀ f : State G → ℝ,
        variance (hardCore G u) f ≤ C * birthEnergy G u f := by
  -- Extract the graph-independent constant in the leaf-removal theorem.
  let k := (1 + 1 / a) / 2
  let K := k / (k - 1)
  have hk : 1 < k := by
    unfold k
    linarith only [(one_lt_div ha).mpr ha']
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hk₁ : 0 < k - 1 := sub_pos.mpr hk
  have hK : 0 < K := by unfold K; positivity
  have hbudget : K / k ≤ K - 1 := by
    apply (div_le_iff₀ hk₀).mpr
    unfold K
    apply le_of_eq
    field_simp [hk₁.ne']
  have hka : k * a < 1 := by
    unfold k
    rw [show (1 + 1 / a) / 2 * a = (a + 1) / 2 by field_simp [ha.ne']; ring]
    linarith only [ha']
  let C := TreeLeafVariance.rationalCost k K a
  have hC : 0 < C := div_pos (mul_pos hK (by positivity)) (sub_pos.mpr hka)
  refine ⟨C, hC, ?_⟩
  intro V _ G hG u hu f
  let S := Finset.univ.filter fun i => 0 < u i
  have hs : Supported u S := by
    intro i hi
    exact le_antisymm (le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hu i).1
  have hku (i : V) : k * u i < 1 := (mul_le_mul_of_nonneg_left (hu i).2 hk₀.le).trans_lt hka
  have hv := forest_weighted_variance G hG S u f hk hK hbudget
    (fun i => (hu i).1) hku hs (fun i hi => (Finset.mem_filter.mp hi).2)
  have hcost (i : V) : TreeLeafVariance.rationalCost k K (u i) ≤ C := by
    unfold C TreeLeafVariance.rationalCost
    apply (div_le_div_iff₀ (sub_pos.mpr (hku i)) (sub_pos.mpr hka)).mpr
    nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr (hu i).2),
      mul_nonneg (mul_nonneg hK.le hk₀.le) (sub_nonneg.mpr (hu i).2)]
  have hsum : (∑ i, mean (hardCore G u) (siteVariance G u i f)) ≤ birthEnergy G u f := by
    unfold birthEnergy mean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ?_ ((hc_prob G u (fun i => (hu i).1)).1 X)
    by_cases hi : Available G X i
    · simp only [siteVariance, dif_pos hi]
      exact mul_le_mul_of_nonneg_right (div_le_self (hu i).1 (by linarith [(hu i).1])) (sq_nonneg _)
    · simp [siteVariance, hi]
  have hnon (i : V) : 0 ≤ mean (hardCore G u) (siteVariance G u i f) :=
    Finset.sum_nonneg fun X _ => mul_nonneg ((hc_prob G u (fun j => (hu j).1)).1 X)
      (siteVariance_nonneg G u i (fun j => (hu j).1) f X)
  calc
    _ ≤ _ := hv
    _ ≤ ∑ i, C * mean (hardCore G u) (siteVariance G u i f) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcost i) (hnon i)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hC.le

attribute [local instance high] Small.stateFintype

/-- A degree-independent discrete-time spectral gap for every acyclic graph,
uniformly over each fixed activity interval below one. -/
theorem forest_gap_below_one {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∀ G : Graph m, G.IsAcyclic →
      ∀ z : ℝ, 0 < z → z ≤ a → c / m ≤ gap G z := by
  obtain ⟨C, hC, hP⟩ := forest_poincare_uniform ha ha'
  refine ⟨1 / (C * (1 + a)), by positivity, ?_⟩
  intro m hm G hG z hz hz'
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Small.gap_bridge]
  refine gap_of_poincare ⟨_, Small.bit_var_pos G hz (Classical.arbitrary _)⟩ ?_
  intro f
  have hvar := hP (Fin m) G hG (fun _ => z) (fun _ => ⟨hz.le, hz'⟩) f
  rw [dirichlet_heatBath G z hz, Fintype.card_fin, div_div, div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb := birthEnergy_nonneg G (fun _ => z) (fun _ => hz) f
  have hfirst := mul_le_mul_of_nonneg_right hvar (by positivity : 0 ≤ (m : ℝ) * (1 + z))
  have hsecond := mul_le_mul_of_nonneg_right hz'
    (mul_nonneg (mul_nonneg hC.le hb) hm'.le)
  linarith only [hfirst, hsecond]

end

end Transition.Local

#print axioms Transition.Local.forest_gap_below_one
#print axioms Transition.Local.forest_poincare_uniform
