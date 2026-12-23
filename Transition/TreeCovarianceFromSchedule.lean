import Transition.TreeCavityInnovations
import Transition.TreeCovarianceNormalization

namespace Transition.TreeField

open Classical Finset P8Hardcore

noncomputable section

set_option maxHeartbeats 2400000

private theorem moment_div_const {Ω : Type*} [Fintype Ω] (μ f g : Ω → ℝ) (a b : ℝ) :
    moment μ (fun X => f X / a) (fun X => g X / b) = moment μ f g / (a * b) := by
  unfold moment
  rw [← div_div, sum_div, sum_div]
  refine sum_congr rfl fun X _ => ?_
  simp only [div_eq_mul_inv]
  ring

private theorem moment_self_eq_mean_square {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) :
    moment μ f f = mean μ (fun X => (f X)^2) := by
  simp only [moment, mean, pow_two, mul_assoc]

private theorem moment_pair_eq_mean_product {Ω : Type*} [Fintype Ω] (μ f g : Ω → ℝ) :
    moment μ f g = mean μ (fun X => f X * g X) := by
  simp only [moment, mean, mul_assoc]

/-- Derives the uniform covariance estimate on an actual finite tree from
its depth-ordered elimination schedule. Activities may vanish. -/
theorem occupancyCovariance_tree_with_root {V : Type} [Fintype V]
    (G : SimpleGraph V) (ht : G.IsTree) (o : V) (u : V → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (19 / 20) * Real.exp 2) :
    OccupancyCovarianceBound G u (40000 / (1 / (1 + (19 / 20) * Real.exp 2)^2)) := by
  let a := (19 / 20 : ℝ) * Real.exp 2
  let c := 1 / (1 + a)^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨steps, hsteps⟩ := Local.rooted_leaf_schedule ht (Finset.univ : Finset V) (mem_univ o)
  have hsupport : Local.Supported u (Finset.univ : Finset V) := by simp [Local.Supported]
  have hclosed : ∀ i ∈ (Finset.univ : Finset V), ∀ j, Local.cavityParent ht o i = some j →
      j ∈ (Finset.univ : Finset V) := fun _ _ _ _ => mem_univ _
  let μ := hardCore G u
  let p := Local.cavityParent ht o
  let r := Local.scheduleOdds steps u
  let q (i : V) := TreeCavity.prob (r i)
  let m (i : V) := mean μ (maskOccupied G i)
  let mp (i : V) := Local.parentOccupancy ht o u i
  let s (i : V) := (1 - mp i) * (1 - m i)
  let w (i : V) := match p i with | none => 0 | some j => -Real.sqrt (q j * q i)
  let raw (i : V) := Local.cavityInnovation ht o r i
  let σ (i : V) := Real.sqrt (m i * (1 - m i))
  let I (i : V) (X : State G) := raw i X / σ i
  have hμ (X : State G) : 0 ≤ μ X := div_nonneg (prod_nonneg fun i _ => (hu i).1)
      (partition_pos G u (fun i => (hu i).1)).le
  have hprob : (∑ X, μ X) = 1 := hardCore_sum G u (fun i => (hu i).1)
  have hr (i : V) : 0 ≤ r i := Local.scheduleOdds_nonneg steps u (fun i => (hu i).1) i
  have hq (i : V) : 0 ≤ q i := TreeCavity.prob_nonneg (hr i)
  have hrec (i : V) : r i = u i / ∏ j ∈ univ.filter (fun j => p j = some i), (1 + r j) := by
    exact hsteps.odds_eq u hclosed i (mem_univ _)
  have hprod (S : Finset V) : 1 ≤ ∏ j ∈ S, (1 + r j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj hS =>
      rw [prod_insert hj]
      nlinarith only [hS, mul_nonneg (hr j) (zero_le_one.trans hS)]
  have hra (i : V) : r i ≤ a := by
    rw [hrec i]
    exact (div_le_self (hu i).1 (hprod _)).trans (hu i).2
  have hqa (i : V) : q i ≤ a / (1 + a) := by
    unfold q TreeCavity.prob
    apply (div_le_div_iff₀ (by linarith [hr i]) (by linarith)).mpr
    nlinarith only [hra i]
  have hm (i : V) : 0 ≤ m i := (occupancy_mean_mem_Icc G μ hμ hprob i).1
  have hm1 (i : V) : m i < 1 := hardCore_occupancy_mean_lt_one G u (fun i => (hu i).1) i
  have hrel (i : V) : m i = q i * (1 - mp i) :=
    (hsteps.innovation_moments u (fun i => (hu i).1) hsupport hclosed i (mem_univ _)).1
  have hmp0 (i : V) : 0 ≤ mp i := by
    unfold mp Local.parentOccupancy
    cases h : Local.cavityParent ht o i with
    | none => exact le_rfl
    | some j => exact hm j
  have hmq (i : V) : m i ≤ q i := by
    rw [hrel]
    exact mul_le_of_le_one_right (hq i) (sub_le_self _ (hmp0 i))
  have hma (i : V) : m i ≤ a / (1 + a) := (hmq i).trans (hqa i)
  have hmp1 (i : V) : mp i < 1 := by
    unfold mp Local.parentOccupancy
    cases h : Local.cavityParent ht o i with
    | none => norm_num
    | some j => exact hm1 j
  have hmpa (i : V) : mp i ≤ a / (1 + a) := by
    unfold mp Local.parentOccupancy
    cases h : Local.cavityParent ht o i with
    | none => exact div_nonneg ha (by linarith)
    | some j => exact hma j
  have hs (i : V) : c ≤ s i ∧ s i ≤ 1 :=
    TreeCavity.similarity_weight_mem_Icc ha ⟨hmp0 i, hmpa i⟩ ⟨hm i, hma i⟩
  have hrow := TreeCavity.parentShift_cavity_square_bound p w r u hr hu hrec
    (fun i j hij => by simp only [w, hij, q])
  have horth (i j : V) (hij : i ≠ j) : moment μ (I i) (I j) = 0 := by
    unfold I
    rw [moment_div_const, moment_pair_eq_mean_product]
    have he := hsteps.innovations_orthogonal u (fun i => (hu i).1) hsupport hclosed
      i (mem_univ _) j (mem_univ _) hij
    change mean μ (fun X => raw i X * raw j X) = 0 at he
    rw [he, zero_div]
  have hsecond (i : V) : moment μ (I i) (I i) ≤ 1 := by
    unfold I
    rw [moment_div_const, moment_self_eq_mean_square]
    have he := (hsteps.innovation_moments u (fun i => (hu i).1) hsupport hclosed i (mem_univ _)).2
    change mean μ (fun X => (raw i X)^2) = m i * (1 - q i) at he
    have hσ : σ i * σ i = m i * (1 - m i) := by
      rw [← pow_two]
      exact Real.sq_sqrt (mul_nonneg (hm i) (sub_pos.mpr (hm1 i)).le)
    rw [he, hσ]
    by_cases hz : m i = 0
    · simp [hz]
    · have hpos : 0 < m i := lt_of_le_of_ne (hm i) (Ne.symm hz)
      exact (div_le_one (mul_pos hpos (sub_pos.mpr (hm1 i)))).mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hmq i) 1) hpos.le)
  have hI (i : V) (X : State G) (hX : 0 < μ X) :
      I i X = normalizedSpin G μ i X - match p i with
        | none => 0
        | some j => w i * Real.sqrt (s j) / Real.sqrt (s i) * normalizedSpin G μ j X := by
    cases hpi : p i with
    | none =>
      have hpi' : Local.cavityParent ht o i = none := hpi
      have hzero : mp i = 0 := by simp [mp, Local.parentOccupancy, hpi']
      have he : m i = q i := by rw [hrel, hzero, sub_zero, mul_one]
      change I i X = normalizedSpin G μ i X - 0
      have hiRaw : raw i X = maskOccupied G i X - q i := by
        simp only [raw, Local.cavityInnovation, hpi', sub_zero, mul_one] <;> rfl
      rw [sub_zero]
      change raw i X / σ i = (maskOccupied G i X - m i) / σ i
      rw [hiRaw, he]
    | some j =>
      have hpi' : Local.cavityParent ht o i = some j := hpi
      have hpar : mp i = m j := by simp only [mp, Local.parentOccupancy, hpi'] <;> rfl
      have hw : w i = -Real.sqrt (q j * q i) := by simp only [w, hpi]
      have hs' : s i = (1 - m j) * (1 - m i) := by simp only [s, hpar]
      have he : m i = q i * (1 - m j) := by rw [hrel, hpar]
      have hiRaw : raw i X = maskOccupied G i X - q i * (1 - maskOccupied G j X) := by
        simp only [raw, Local.cavityInnovation, hpi'] <;> rfl
      have hreg := normalized_leafInnovation_on_support G μ hμ hprob i j (hq i) (hq j)
        (hmp1 j) (hm1 i) (hm1 j) (hrel j) he hX
      change raw i X / σ i = normalizedSpin G μ i X -
        w i * Real.sqrt (s j) / Real.sqrt (s i) * normalizedSpin G μ j X
      rw [hiRaw, hw, hs']
      exact hreg
  exact occupancyCovariance_of_parent_innovations_on_support G u (fun i => (hu i).1)
    p w s hc hs hrow I hI horth hsecond

theorem tree_occupancyCovariance_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V], ∀ G : SimpleGraph V, G.IsTree →
      ∀ o : V, ∀ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ (19 / 20) * Real.exp 2) →
        OccupancyCovarianceBound G u C := by
  let C := (40000 : ℝ) / (1 / (1 + (19 / 20) * Real.exp 2)^2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ G ht o u hu
  exact occupancyCovariance_tree_with_root G ht o u hu

end

end Transition.TreeField

#print axioms Transition.TreeField.tree_occupancyCovariance_uniform
