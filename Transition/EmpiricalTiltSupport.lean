import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact
import Transition.GeometryVacancyFineNearUpper
import Transition.GeometryVacancyFineNearPair
import Transition.GeometryVacancyFineNearLowWhp
import Transition.SmallActivityBridgeSelection

namespace Transition.Empirical

open Classical Filter MeasureTheory Set P8Hardcore
open scoped Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1500000

theorem measure_lt_eq_zero_of_tendsto {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {μs : ℕ → ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) {f : Ω → ℝ} (hf : Continuous f) (c : ℝ)
    (hsmall : Tendsto (fun i => (μs i : Measure Ω) {x | f x < c}) atTop (𝓝 0)) :
    (μ : Measure Ω) {x | f x < c} = 0 := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμ hf
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmap (isOpen_Iio (a := c))
  simp only [ProbabilityMeasure.map_apply' _ _ measurableSet_Iio] at hle
  exact le_antisymm (hle.trans_eq hsmall.liminf_eq) bot_le

/-- Occupation at the covering root is a continuous observable of the
empirical spin law. -/
def rootOccupation {V : Type} (o : V) (μ : ProbabilityMeasure (V → Bool)) : ℝ :=
  (μ : Measure (V → Bool)) {ω | ω o = true} |>.toReal

theorem continuous_rootOccupation {V : Type} [Countable V] (o : V) :
    Continuous (rootOccupation o) := by
  let f : (V → Bool) →ᵇ ℝ :=
    ⟨⟨fun ω => if ω o = true then 1 else 0,
      (continuous_of_discreteTopology : Continuous (fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
        (continuous_apply o)⟩, 1, by
          intro x y
          by_cases hx : x o = true <;> by_cases hy : y o = true <;>
            norm_num [hx, hy, Real.dist_eq]⟩
  have hm : MeasurableSet {ω : V → Bool | ω o = true} := by
    change MeasurableSet ((fun ω : V → Bool => ω o) ⁻¹' {true})
    exact (measurable_pi_apply o) (measurableSet_singleton true)
  have hf : (f : (V → Bool) → ℝ) =
      ({ω : V → Bool | ω o = true} : Set (V → Bool)).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    change (if ω o = true then (1 : ℝ) else 0) = _
    by_cases h : ω o = true <;> simp [Set.indicator, h]
  have he (μ : ProbabilityMeasure (V → Bool)) :
      rootOccupation o μ = ∫ ω, f ω ∂(μ : Measure (V → Bool)) := by
    simp only [hf, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [show rootOccupation o = _ from funext he]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

scoped instance (priority := high) empiricalLawMeasurableSpace {V : Type} [Countable V] :
    MeasurableSpace (ProbabilityMeasure (V → Bool)) := borel _

scoped instance empiricalLawBorelSpace {V : Type} [Countable V] :
    BorelSpace (ProbabilityMeasure (V → Bool)) := ⟨rfl⟩

theorem no_low_occupation_atom {V : Type} [Countable V]
    {μ : ProbabilityMeasure (ProbabilityMeasure (V → Bool))}
    {μs : ℕ → ProbabilityMeasure (ProbabilityMeasure (V → Bool))}
    (hμ : Tendsto μs atTop (𝓝 μ)) (o : V) (d : ℕ) (c : ℝ)
    (hsmall : Tendsto (fun i => (μs i : Measure _) {π | (d : ℝ) * rootOccupation o π < c})
      atTop (𝓝 0)) {π : ProbabilityMeasure (V → Bool)}
    (hπ : (d : ℝ) * rootOccupation o π < c) :
    (μ : Measure _) {π} = 0 := by
  have hf : Continuous (fun π => (d : ℝ) * rootOccupation o π) :=
    continuous_const.mul (continuous_rootOccupation o)
  have hz := measure_lt_eq_zero_of_tendsto hμ hf c hsmall
  have hsub : ({π} : Set (ProbabilityMeasure (V → Bool))) ⊆
      {π | (d : ℝ) * rootOccupation o π < c} := singleton_subset_iff.mpr hπ
  exact le_antisymm ((measure_mono (μ := (μ : Measure _)) hsub).trans_eq hz) bot_le

theorem homogeneous_rootOccupation_lt {V : Type} {T : SimpleGraph V} {d : ℕ} {z : ℝ}
    (hL : 2 ≤ L d) (hz : z ≤ 1.05) (o : V) {π : ProbabilityMeasure (V → Bool)}
    (h : TreeMarkovLaw T d (π : Measure (V → Bool)) z) :
    (d : ℝ) * rootOccupation o π < L d + 0.25 := by
  obtain ⟨q, hq, hq', he, hroot⟩ := h
  have hocc := (hroot o).1
  change rootOccupation o π = q at hocc
  rw [hocc]
  have hq₁ : 0 < 1 - q := by linarith
  have hr : q ≤ q / (1 - q) := (le_div_iff₀ hq₁).mpr (by nlinarith [sq_nonneg q])
  have ha : 0 ≤ 1 - q / (1 - q) := by
    rw [sub_nonneg, div_le_one hq₁]
    linarith
  have hb : 1 - q / (1 - q) ≤ Real.exp (-q) := by
    linarith only [hr, Real.add_one_le_exp (-q)]
  have hp :=
    pow_le_pow_left₀ ha hb d
  rw [← Real.exp_nat_mul] at hp
  have hqexp : q ≤ 1.05 * Real.exp (-(d : ℝ) * q) := by
    have hcoeff : z * (1-q) ≤ 1.05 := calc
      _ ≤ 1.05 * (1-q) := mul_le_mul_of_nonneg_right hz hq₁.le
      _ ≤ 1.05 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ = _ := mul_one _
    conv_lhs => rw [he]
    simpa only [mul_neg, neg_mul] using
      mul_le_mul hcoeff hp (pow_nonneg ha _) (by norm_num : (0 : ℝ) ≤ 1.05)
  by_contra! hlarge
  have hd : d ≠ 0 := by
    rintro rfl
    norm_num [L] at hL
  have hpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hE : Real.exp (-(d : ℝ) * q) ≤ Real.exp (-(L d)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, L, Real.exp_log hpos] at hE
  have hy : q * d ≤ 1.05 := (le_div_iff₀ hpos).mp <| by
    rw [div_eq_mul_inv]
    exact hqexp.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  nlinarith only [hlarge, hL, hy]

open Finset Band Field.Fine.Refined
attribute [local instance high] Small.stateFintype

def empiricalLaw {V : Type} {d m : ℕ} {N : V → Fin d → V} {o : V} {G : Graph m}
    {s : Fin m → Bool} (c : RandomCover N o G s) : ProbabilityMeasure (V → Bool) :=
  ⟨c.spinLaw, inferInstance⟩

theorem empiricalLaw_occupation {V : Type} {d m : ℕ} {N : V → Fin d → V} {o : V} {G : Graph m}
    (X : State G) (c : RandomCover N o G (fun i => decide (i ∈ X.val))) :
    (d : ℝ) * rootOccupation o (empiricalLaw c) = fraction d X := by
  have h := c.spin_freq {o} (fun _ => true)
  rw [c.occupied, show ({o} : Finset V).restrict (π := fun _ => Bool) ⁻¹' {(fun _ => true)} =
      {ω : V → Bool | ω o = true} from by
      ext ω
      exact occupied_eq o ω] at h
  simp only [decide_eq_true_eq, filter_univ_mem] at h
  change rootOccupation o (empiricalLaw c) = (X.val.card : ℝ) / m at h
  unfold fraction
  rw [h]

private theorem empiricalDensity_nonneg {m : ℕ} (G : Graph m) (z : ℝ)
    (f : State G → ℝ) (X : State G) : 0 ≤ Field.Fine.Refined.density G z f X :=
  mul_nonneg (hardCore_pos _ _ (fun _ => Real.exp_pos _) X).le (sq_nonneg _)

/-- Distribution of the actual empirical spin law under a normalized
square tilt on the finite state space. -/
def empiricalTilt {V : Type} [Countable V] {d m : ℕ} {N : V → Fin d → V} {o : V}
    (G : Graph m) (z : ℝ) (f : State G → ℝ) (hf : normSq (law G (Real.exp z)) f = 1)
    (c : ∀ X : State G, RandomCover N o G (fun i => decide (i ∈ X.val))) :
    ProbabilityMeasure (ProbabilityMeasure (V → Bool)) := by
  refine ⟨∑ X, ENNReal.ofReal (Field.Fine.Refined.density G z f X) • Measure.dirac (empiricalLaw (c X)), ⟨?_⟩⟩
  simp only [Measure.finset_sum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ => empiricalDensity_nonneg G z f X)]
  exact (congrArg ENNReal.ofReal hf).trans ENNReal.ofReal_one

theorem empiricalTilt_apply {V : Type} [Countable V] {d m : ℕ} {N : V → Fin d → V}
    {o : V} (G : Graph m) (z : ℝ) (f : State G → ℝ) (hf : normSq (law G (Real.exp z)) f = 1)
    (c : ∀ X : State G, RandomCover N o G (fun i => decide (i ∈ X.val)))
    {E : Set (ProbabilityMeasure (V → Bool))} (hE : MeasurableSet E) :
    (empiricalTilt G z f hf c : Measure _) E =
      ENNReal.ofReal (weight G z f (fun X => empiricalLaw (c X) ∈ E)) := by
  change (∑ X, ENNReal.ofReal (Field.Fine.Refined.density G z f X) • Measure.dirac (empiricalLaw (c X))) E = _
  simp only [Measure.finset_sum_apply, weight_eq]
  unfold mean
  rw [ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg
    (empiricalDensity_nonneg G z f X)
    (by split <;> norm_num))]
  apply sum_congr rfl
  intro X _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hE]
  by_cases hX : empiricalLaw (c X) ∈ E <;> simp [Set.indicator, hX]

theorem homogeneous_atom_of_rare {V : Type} [Countable V] {d : ℕ} (hL : 2 ≤ L d)
    {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z : ℕ → ℝ} {f : ∀ i, State (G i) → ℝ}
    {T : SimpleGraph V} {N : V → Fin d → V} {o : V} {l : ℝ} (hl : l ≤ 1.05)
    (hf : ∀ i, normSq (law (G i) (Real.exp (z i))) (f i) = 1)
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    {μ : ProbabilityMeasure (ProbabilityMeasure (V → Bool))}
    (hμ : Tendsto (fun i => empiricalTilt (G i) (z i) (f i) (hf i) (c i)) atTop (𝓝 μ))
    (hrare : Tendsto (fun i => weight (G i) (z i) (f i) (fun X => fraction d X < L d + 0.25))
      atTop (𝓝 0))
    {π : ProbabilityMeasure (V → Bool)} (hπ : TreeMarkovLaw T d (π : Measure _) l) :
    (μ : Measure _) {π} = 0 := by
  refine no_low_occupation_atom hμ o d (L d + 0.25) ?_ (homogeneous_rootOccupation_lt hL hl o hπ)
  have hE : IsOpen {π : ProbabilityMeasure (V → Bool) | (d : ℝ) * rootOccupation o π < L d + 0.25} :=
    isOpen_lt (continuous_const.mul (continuous_rootOccupation o)) continuous_const
  have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrare
  rw [Function.comp_def, ENNReal.ofReal_zero] at hconv
  refine hconv.congr fun i => ?_
  rw [empiricalTilt_apply _ _ _ _ _ hE.measurableSet]
  simp only [Set.mem_setOf_eq, empiricalLaw_occupation]

section Cylinder

variable {V : Type} [Countable V] {d : ℕ} {N : V → Fin d → V} {S : Finset V}

private def cylinderChange (N : V → Fin d → V) (l : ℝ) (v : V) (x : ↑S → Bool) :
    (V → Bool) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s => delta N l v x (readSpin (scope N v S) s),
      (continuous_of_discreteTopology : Continuous (delta N l v x)).comp
        (continuous_pi fun (j : ↑(scope N v S)) => continuous_apply j.val)⟩

omit [Countable V] in
theorem cylinderChange_apply (l : ℝ) (v : V) (x : ↑S → Bool) (s : V → Bool) :
    cylinderChange N l v x s = atom x s - resample N l v (atom x) s := by
  exact delta_read N l v x s

def cylinderError (N : V → Fin d → V) (l : ℝ) (v : V) (x : ↑S → Bool)
    (π : ProbabilityMeasure (V → Bool)) : ℝ :=
  ∫ s, cylinderChange N l v x s ∂(π : Measure _)

theorem cylinderError_eq_integral (l : ℝ) (v : V) (x : ↑S → Bool)
    (π : ProbabilityMeasure (V → Bool)) :
    cylinderError N l v x π = ∫ s, delta N l v x (readSpin (scope N v S) s) ∂(π : Measure _) :=
  rfl

theorem cylinderError_continuous (l : ℝ) (v : V) (x : ↑S → Bool) :
    Continuous (cylinderError N l v x) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction _

private theorem cylinderError_cover {m : ℕ} {G : Graph m} {o : V} {s : Fin m → Bool}
    (c : RandomCover N o G s) (ρ : Fin m → V → Fin m)
    (hρ : ∀ w, c.proj w = ρ (c.proj w o)) (l : ℝ) (v : V) (x : ↑S → Bool) :
    cylinderError N l v x (empiricalLaw c) = residualAvg N l ρ s v S x := by
  letI := c.space
  change (∫ w, cylinderChange N l v x w ∂c.law.map (fun w => s ∘ c.proj w)) = _
  rw [integral_map c.spin_measurable.aemeasurable
    (cylinderChange N l v x).continuous.aestronglyMeasurable]
  simp only [cylinderChange_apply]
  exact c.root_average ρ hρ (fun w => atom x w - resample N l v (atom x) w)

private theorem cylinderError_variation (l z : ℝ) (v : V) (x : ↑S → Bool)
    (π : ProbabilityMeasure (V → Bool)) :
    |cylinderError N l v x π - cylinderError N z v x π| ≤
      ∑ y : ↑(scope N v S) → Bool, |delta N l v x y - delta N z v x y| := by
  unfold cylinderError
  rw [← integral_sub ((cylinderChange N l v x).integrable (μ := (π : Measure _)))
    ((cylinderChange N z v x).integrable (μ := (π : Measure _)))]
  rw [← Real.norm_eq_abs]
  have hnorm : ∀ᵐ w ∂(π : Measure (V → Bool)),
      ‖cylinderChange N l v x w - cylinderChange N z v x w‖ ≤
        ∑ y : ↑(scope N v S) → Bool, |delta N l v x y - delta N z v x y| :=
    Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun y => |delta N l v x y - delta N z v x y|)
        (fun y _ => abs_nonneg _) (mem_univ (readSpin (scope N v S) w))
  simpa only [measureReal_univ_eq_one, mul_one] using norm_integral_le_of_norm_le_const hnorm

private theorem square_mean_le {A : Type} [Fintype A] {p : A → ℝ}
    (hp : IsProbability p) (f : A → ℝ) :
    (mean p f)^2 ≤ mean p (fun w => (f w)^2) := by
  have h : 0 ≤ mean p (fun w => (f w - mean p f)^2) :=
    sum_nonneg fun w _ => mul_nonneg (hp.1 w) (sq_nonneg _)
  have he :
      mean p (fun w => (f w - mean p f)^2) =
        mean p (fun w => (f w)^2) - (mean p f)^2 := by
    let M := mean p f
    calc
      _ = ∑ w, (p w * (f w)^2 - (2 * M) * (p w * f w) + M^2 * p w) :=
        sum_congr rfl fun w _ => by dsimp only [M]; ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.2, mul_one]
                  dsimp only [M, mean]
                  ring
  linarith only [h, he]

omit [Countable V] in
theorem mixed_cover_residual_bound {m : ℕ} [Nonempty (Fin m)] {G : Graph m} {o : V}
    {T : SimpleGraph V} (hN : TreePorts T N) (hdeg : Local.DegreeLE G d)
    {A : Type} [Fintype A] (p : A → ℝ) (hp : IsProbability p)
    (ρ : A → Fin m → V → Fin m) (hρ : ∀ w j, Covers N G (ρ w j))
    (ho : ∀ w j, ρ w j o = j)
    (c : ∀ X : State G, RandomCover N o G (fun j => decide (j ∈ X.val)))
    (v : V) (x : ↑S → Bool) {r : ℕ} (hv : ∃ p : T.Walk o v, p.length ≤ r)
    (hS : ∀ j ∈ S, ∃ p : T.Walk o j, p.length ≤ r)
    {z : ℝ} (hz : 0 < z) (u : State G → ℝ) (hu : normSq (law G z) u = 1)
    (hc : ∀ X, cylinderError N z v x (empiricalLaw (c X)) =
      mean p fun w => residualAvg N z (ρ w) (fun j => decide (j ∈ X.val)) v S x)
    {t : ℝ} (ht : 0 < t) :
    let M : ℝ := ((d + 1)^r : ℕ)
    mean (law G z) (fun X => (u X)^2 * (cylinderError N z v x (empiricalLaw (c X)))^2) ≤
      2*(8*M^2*(birthEnergy G (fun _ => z) u/m/t+t) + 8*M^2*((d+1)^(max (r+r) 1):ℕ)/m) +
        2*(badRootFraction G r)^2 := by
  intro M
  let a (w : A) (X : State G) := residualAvg N z (ρ w) (fun j => decide (j ∈ X.val)) v S x
  let B := 2*(8*M^2*(birthEnergy G (fun _ => z) u/m/t+t) +
    8*M^2*((d+1)^(max (r+r) 1):ℕ)/m) + 2*(badRootFraction G r)^2
  have hb (w : A) : mean (law G z) (fun X => (u X)^2 * (a w X)^2) ≤ B := by
    let F := fun y : ↑S → Bool => if y = x then (1 : ℝ) else 0
    have hF (y : ↑S → Bool) : 0 ≤ F y ∧ F y ≤ 1 := by
      unfold F
      split <;> norm_num
    exact tilted_cover_residual_free hN (hρ w) (ho w) hv hS hz hdeg F hF ht u hu
  calc
    _ ≤ mean (law G z) (fun X => (u X)^2 * mean p (fun w => (a w X)^2)) := by
      unfold mean
      apply sum_le_sum
      intro X _
      change law G z X * ((u X)^2 * (cylinderError N z v x (empiricalLaw (c X)))^2) ≤ _
      rw [hc X]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (square_mean_le hp (fun w => a w X)) (sq_nonneg _))
        (hardCore_pos _ _ (fun _ => hz) X).le
    _ = mean p (fun w => mean (law G z) (fun X => (u X)^2 * (a w X)^2)) := by
      unfold mean
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      exact sum_congr rfl fun X _ => by ring
    _ ≤ B := by
      unfold mean
      calc
        _ ≤ ∑ w, p w * B := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hb w) (hp.1 w)
        _ = B := by rw [← sum_mul, hp.2, one_mul]

end Cylinder

section Selection

variable {V : Type} [Countable V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V} {o : V}
  {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z : ℕ → ℝ} {l : ℝ}
  {u : ∀ i, State (G i) → ℝ}

theorem cylinderError_weight_vanish
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hz : Tendsto (fun i => Real.exp (z i)) atTop (𝓝 l))
    (v : V) (S : Finset V) (x : ↑S → Bool) {ε : ℝ} (hε : 0 < ε)
    (hm : Tendsto (fun i => mean (law (G i) (Real.exp (z i))) (fun X =>
      (u i X)^2 * (cylinderError N (Real.exp (z i)) v x (empiricalLaw (c i X)))^2)) atTop (𝓝 0)) :
    Tendsto (fun i => weight (G i) (z i) (u i)
      (fun X => ε < |cylinderError N l v x (empiricalLaw (c i X))|)) atTop (𝓝 0) := by
  let e i := ∑ y : ↑(scope N v S) → Bool, |delta N l v x y - delta N (Real.exp (z i)) v x y|
  have hl : 0 ≤ l := ge_of_tendsto hz (Eventually.of_forall fun _ => Real.exp_nonneg _)
  have ht : Tendsto e atTop (𝓝 0) := by
    have h (y : ↑(scope N v S) → Bool) :
        Tendsto (fun i => |delta N l v x y - delta N (Real.exp (z i)) v x y|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := delta N l v x y)).sub
        (delta_tendsto N v x y hz hl)).abs
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun y _ => h y)
  have hε' : 0 < (ε / 2)^2 := by positivity
  have hm' := hm.div_const ((ε / 2)^2)
  rw [zero_div] at hm'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm' ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    rw [weight_eq]
    exact sum_nonneg fun X _ => mul_nonneg (empiricalDensity_nonneg _ _ _ _)
      (by dsimp only; split <;> norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with i hi
  let a X := cylinderError N l v x (empiricalLaw (c i X))
  let b X := cylinderError N (Real.exp (z i)) v x (empiricalLaw (c i X))
  rw [weight_eq, mean, mean, sum_div]
  refine sum_le_sum fun X _ => ?_
  have h : |a X| ≤ |b X| + e i := by
    rw [show a X = b X + (a X - b X) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (cylinderError_variation _ _ _ _ _) _)
  have ht : (if ε < |a X| then (1 : ℝ) else 0) ≤ (b X)^2 / (ε/2)^2 := by
    split_ifs with hp
    · apply (one_le_div hε').mpr
      have hh : ε/2 ≤ |b X| := by linarith only [h, hi, hp]
      rw [← sq_abs (b X)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0 ≤ |b X| + ε/2)]
    · positivity
  simpa only [Field.Fine.Refined.density, mul_assoc, mul_div_assoc] using
    mul_le_mul_of_nonneg_left ht (empiricalDensity_nonneg _ _ _ X)

theorem cylinderError_vanishing (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hdeg : ∀ i, Local.DegreeLE (G i) d) (hT : T.IsTree) (hN : TreePorts T N)
    (ρ : ∀ i, Fin (n i) → V → Fin (n i)) (hρ : ∀ i j, Covers N (G i) (ρ i j))
    (ho : ∀ i j, ρ i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hc : ∀ i X w, (c i X).proj w = ρ i ((c i X).proj w o))
    (hz : Tendsto (fun i => Real.exp (z i)) atTop (𝓝 l))
    (hu : ∀ i, normSq (law (G i) (Real.exp (z i))) (u i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => Real.exp (z i)) (u i) / (n i : ℝ))
      atTop (𝓝 0))
    (v : V) (S : Finset V) (x : ↑S → Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => weight (G i) (z i) (u i)
      (fun X => ε < |cylinderError N l v x (empiricalLaw (c i X))|)) atTop (𝓝 0) := by
  let E i (X : State (G i)) := ε < |cylinderError N l v x (empiricalLaw (c i X))|
  let w i := weight (G i) (z i) (u i) (E i)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun i => ha.trans_le ?_), ?_⟩
  · rw [weight_eq]
    unfold mean
    exact sum_nonneg fun X _ => mul_nonneg (empiricalDensity_nonneg _ _ _ _)
      (by dsimp only; split <;> norm_num)
  intro η hη
  apply Classical.byContradiction
  intro h
  have hfreq : ∃ᶠ i in atTop, η ≤ w i := by
    simpa only [Filter.Frequently, not_le] using h
  obtain ⟨α, hα, hα'⟩ := extraction_of_frequently_atTop hfreq
  have hαt := hα.tendsto_atTop
  obtain ⟨β, hβ, X, hX, hres⟩ := select_cover_residuals_sublinear
    (n := n ∘ α) (fun i => hn (α i)) (hn'.comp hαt) (fun i => G (α i))
    (fun i => hdeg (α i)) hT.1 hN (fun i => ρ (α i)) (fun i => hρ (α i))
    (fun i => ho (α i)) (fun r => (hbad r).comp hαt)
    (fun i => Real.exp_pos (z (α i))) (fun i => u (α i)) (fun i => hu (α i))
    (he.comp hαt) (fun i => E (α i)) hη (Eventually.of_forall hα')
  let φ := α ∘ β
  have hφ := (hα.comp hβ).tendsto_atTop
  let b i := cylinderError N (Real.exp (z (φ i))) v x (empiricalLaw (c (φ i) (X i)))
  let a i := cylinderError N l v x (empiricalLaw (c (φ i) (X i)))
  have hb : Tendsto b atTop (𝓝 0) := (hres v S x).congr fun i =>
    (cylinderError_cover (c (φ i) (X i)) (ρ (φ i)) (hc (φ i) (X i)) _ _ _).symm
  have hl : 0 ≤ l := ge_of_tendsto hz (Eventually.of_forall fun _ => Real.exp_nonneg _)
  let e i := ∑ y : ↑(scope N v S) → Bool,
    |delta N l v x y - delta N (Real.exp (z (φ i))) v x y|
  have het : Tendsto e atTop (𝓝 0) := by
    have h (y : ↑(scope N v S) → Bool) :
        Tendsto (fun i => |delta N l v x y - delta N (Real.exp (z (φ i))) v x y|)
          atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        ((tendsto_const_nhds (x := delta N l v x y)).sub
          (delta_tendsto N v x y (hz.comp hφ) hl)).abs
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun y _ => h y)
  have hdiff : ∀ i, |a i - b i| ≤ e i := fun i => cylinderError_variation _ _ _ _ _
  have habs : Tendsto (fun i => |a i|) atTop (𝓝 0) := by
    have hu' : Tendsto (fun i => |b i| + e i) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_add] using hb.abs.add het
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu'
      (fun i => abs_nonneg _) (fun i => ?_)
    rw [show a i = b i + (a i - b i) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (hdiff i) _)
  obtain ⟨i, hi⟩ := (habs.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge hi.le) (hX i)

theorem empiricalTilt_gibbs_of_vanishing (hT : T.IsTree) (hN : TreePorts T N) (hl : 0 ≤ l)
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hu : ∀ i, normSq (law (G i) (Real.exp (z i))) (u i) = 1)
    (hmass : ∀ (v : V) (S : Finset V) (x : ↑S → Bool) (ε : ℝ), 0 < ε →
      Tendsto (fun i => weight (G i) (z i) (u i)
        (fun X => ε < |cylinderError N l v x (empiricalLaw (c i X))|)) atTop (𝓝 0))
    {μ : ProbabilityMeasure (ProbabilityMeasure (V → Bool))}
    (hμ : Tendsto (fun i => empiricalTilt (G i) (z i) (u i) (hu i) (c i)) atTop (𝓝 μ)) :
    Filter.Eventually (fun π : ProbabilityMeasure (V → Bool) => TreeGibbs T (π : Measure _) l)
      (ae (μ : Measure (ProbabilityMeasure (V → Bool)))) := by
  have hsmall (v : V) (S : Finset V) (x : ↑S → Bool) (j : ℕ) :
      ∀ᵐ π ∂(μ : Measure _), |cylinderError N l v x π| ≤ 1 / ((j : ℝ) + 1) := by
    let ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let g := fun π => -|cylinderError N l v x π|
    have hg : Continuous g := (cylinderError_continuous l v x).abs.neg
    let E := {π | g π < -ε}
    have hE : IsOpen E := isOpen_lt hg continuous_const
    have hmass' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hmass v S x ε hε)
    rw [Function.comp_def, ENNReal.ofReal_zero] at hmass'
    have hmass'' : Tendsto (fun i => (empiricalTilt (G i) (z i) (u i) (hu i) (c i) :
        Measure _) E) atTop (𝓝 0) := hmass'.congr fun i => by
      rw [empiricalTilt_apply _ _ _ _ _ hE.measurableSet]
      simp only [E, Set.mem_setOf_eq, g, neg_lt_neg_iff]
    have hzero := measure_lt_eq_zero_of_tendsto hμ hg (-ε) hmass''
    rw [ae_iff]
    simpa only [g, neg_lt_neg_iff, not_le] using hzero
  have hvanish : ∀ᵐ π ∂(μ : Measure _), ∀ (v : V) (S : Finset V) (x : ↑S → Bool),
      cylinderError N l v x π = 0 := by
    filter_upwards [ae_all_iff.mpr (fun v => ae_all_iff.mpr (fun S =>
      ae_all_iff.mpr (fun x => ae_all_iff.mpr (hsmall v S x))))] with π hπ
    intro v S x
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat
    exact abs_eq_zero.mp (le_antisymm
      (ge_of_tendsto hlim (Eventually.of_forall (hπ v S x))) (abs_nonneg _))
  filter_upwards [hvanish] with π hπ
  apply CylinderSite.tree_gibbs (N := N) _ hl hN hT
  apply CylinderSite.of_spin_residual (μ := fun _ : ℕ => (π : Measure _)) (z := fun _ => l)
    (fun _ => inferInstance) (fun _ _ => tendsto_const_nhds) tendsto_const_nhds hl
  intro v S x
  have hh := hπ v S x
  simp only [cylinderError, cylinderChange_apply] at hh
  rw [hh]
  exact tendsto_const_nhds

/-- Both eigenfunction tilts use this implication for fixed covering
bijections. Its energy hypothesis is sublinear birth energy of the square
root of the density relative to Gibbs. -/
theorem empiricalTilt_gibbs (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hdeg : ∀ i, Local.DegreeLE (G i) d) (hT : T.IsTree) (hN : TreePorts T N)
    (ρ : ∀ i, Fin (n i) → V → Fin (n i)) (hρ : ∀ i j, Covers N (G i) (ρ i j))
    (ho : ∀ i j, ρ i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hc : ∀ i X w, (c i X).proj w = ρ i ((c i X).proj w o))
    (hz : Tendsto (fun i => Real.exp (z i)) atTop (𝓝 l))
    (hu : ∀ i, normSq (law (G i) (Real.exp (z i))) (u i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => Real.exp (z i)) (u i) / (n i : ℝ))
      atTop (𝓝 0))
    {μ : ProbabilityMeasure (ProbabilityMeasure (V → Bool))}
    (hμ : Tendsto (fun i => empiricalTilt (G i) (z i) (u i) (hu i) (c i)) atTop (𝓝 μ)) :
    Filter.Eventually (fun π : ProbabilityMeasure (V → Bool) => TreeGibbs T (π : Measure _) l)
      (ae (μ : Measure (ProbabilityMeasure (V → Bool)))) :=
  empiricalTilt_gibbs_of_vanishing hT hN
    (ge_of_tendsto hz (Eventually.of_forall fun _ => Real.exp_nonneg _)) c hu
    (fun v S x _ hε => cylinderError_vanishing hn hn' hdeg hT hN ρ hρ ho hbad c hc hz hu he v S x hε) hμ

end Selection

open Local

theorem eigenTilt_energy {m d : ℕ} (F : Graph m) (hm : 0 < m)
    (hd : DegreeLE F d) {x : ℝ} (f : State F → ℝ)
    (hn : normSq (law F (Real.exp x)) f = 1)
    (hE : ∀ X, step (heatBath F (Real.exp x)) f X = (1 - gap F (Real.exp x)) * f X) :
    let g := gradientEnvelope F x f
    normSq (law F (Real.exp x)) g = 1 ∧
      birthEnergy F (fun _ => Real.exp x) f ≤ 1 + Real.exp x ∧
      birthEnergy F (fun _ => Real.exp x) g ≤ Real.exp x * (2 * (d : ℝ) + 1) := by
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let γ := (m : ℝ) * (1 + Real.exp x) * gap F (Real.exp x)
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hgap : 0 < gap F (Real.exp x) := by
    rw [Small.gap_bridge]
    exact gap_positive_general F (Real.exp_pos x)
  have hγ : 0 < γ := mul_pos (by positivity) hgap
  have hgUpper : gap F (Real.exp x) ≤ 1 / (m : ℝ) := by
    rw [Small.gap_bridge]
    simpa only [Fintype.card_fin] using gap_upper (Fin m) F (Real.exp x) (Real.exp_pos x)
  have hu : γ ≤ 1 + Real.exp x := by
    unfold γ
    refine (mul_le_mul_of_nonneg_left hgUpper (by positivity)).trans_eq ?_
    field_simp [hp.ne']
  have he := birth_eigen_of_heatBath F (Real.exp_pos x) f hE
  have hD : birthEnergy F (fun _ => Real.exp x) f = γ := by
    rw [← generator_diagonal F _ (fun _ => Real.exp_pos _)]
    calc
      _ = γ * normSq (law F (Real.exp x)) f := by
        unfold normSq mean
        rw [mul_sum]
        apply sum_congr rfl
        intro X _
        dsimp only
        rw [he]
        unfold γ law
        ring
      _ = _ := by rw [hn, mul_one]
  have h := normalized_gradient_tilt_energy F hd (Real.exp_pos x) hγ hu f hn hD he
  dsimp only at h ⊢
  exact ⟨h.1, hD.trans_le hu, h.2⟩

theorem energy_per_vertex_vanish {n : ℕ → ℕ} {G : ∀ i, Graph (n i)}
    {z : ℕ → ℝ} {u : ∀ i, State (G i) → ℝ} (hn : Tendsto n atTop atTop)
    {C : ℝ} (hC : ∀ i, birthEnergy (G i) (fun _ => Real.exp (z i)) (u i) ≤ C) :
    Tendsto (fun i => birthEnergy (G i) (fun _ => Real.exp (z i)) (u i) / (n i : ℝ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => C / (n i : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ((tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun i => ?_) (fun i => ?_)
  · exact div_nonneg (birthEnergy_nonneg _ _ (fun _ => Real.exp_pos _) _) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (hC i) (Nat.cast_nonneg _)

section Eigenmodes

variable {V : Type} [Countable V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V} {o : V}
  {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z : ℕ → ℝ} {b : ℝ}
  {f : ∀ i, State (G i) → ℝ}

theorem eigenTiltLimitOnFixedCovers (hL : 2 ≤ L d)
    {P : ∀ m, Graph m → Prop} (hP : Table.SequenceExclusion d P)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hreg : ∀ i j, ((G i).neighborSet j).ncard = d) (hgraphs : ∀ᶠ i in atTop, P (n i) (G i))
    (hhost : RandomMark.Hosts n G) (hT : T.IsTree) (hN : TreePorts T N)
    (ρ : ∀ i, Fin (n i) → V → Fin (n i)) (hρ : ∀ i j, Covers N (G i) (ρ i j))
    (ho : ∀ i j, ρ i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hc : ∀ i X w, (c i X).proj w = ρ i ((c i X).proj w o))
    (hz : Tendsto z atTop (𝓝 b)) (hwindow : ∀ i, 0 ≤ z i ∧ z i ≤ Real.log 1.05)
    (hf : ∀ i, normSq (law (G i) (Real.exp (z i))) (f i) = 1)
    (heig : ∀ i X, step (heatBath (G i) (Real.exp (z i))) (f i) X =
      (1 - gap (G i) (Real.exp (z i))) * f i X)
    (hgap : Tendsto (fun i => clockScale (V := Fin (n i)) (z i) *
      gap (G i) (Real.exp (z i))) atTop (𝓝 0)) :
    let g i := gradientEnvelope (G i) (z i) (f i)
    ∃ hg : ∀ i, normSq (law (G i) (Real.exp (z i))) (g i) = 1,
      (∀ μ, Tendsto (fun i => empiricalTilt (G i) (z i) (f i) (hf i) (c i)) atTop (𝓝 μ) →
        Filter.Eventually (fun π : ProbabilityMeasure (V → Bool) => TreeGibbs T (π : Measure _) (Real.exp b))
          (ae (μ : Measure (ProbabilityMeasure (V → Bool))))) ∧
      (∀ μ, Tendsto (fun i => empiricalTilt (G i) (z i) (g i) (hg i) (c i)) atTop (𝓝 μ) →
        Filter.Eventually (fun π : ProbabilityMeasure (V → Bool) => TreeGibbs T (π : Measure _) (Real.exp b))
          (ae (μ : Measure (ProbabilityMeasure (V → Bool)))) ∧
        ∀ π : ProbabilityMeasure (V → Bool),
          TreeMarkovLaw T d (π : Measure _) (Real.exp b) →
            (μ : Measure (ProbabilityMeasure (V → Bool))) {π} = 0) := by
  intro g
  have hdeg (i : ℕ) : DegreeLE (G i) d := fun j => (hreg i j).le
  have hexp (i : ℕ) : Real.exp (z i) ≤ 1.05 :=
    (Real.exp_le_exp.mpr (hwindow i).2).trans_eq (Real.exp_log (by norm_num))
  have hE (i : ℕ) := eigenTilt_energy (G i) (hn i) (hdeg i) (f i) (hf i) (heig i)
  have hact : Tendsto (fun i => Real.exp (z i)) atTop (𝓝 (Real.exp b)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hz
  have hlimact := le_of_tendsto hact (Eventually.of_forall hexp)
  refine ⟨fun i => (hE i).1, ?_, ?_⟩
  · intro μ hμ
    exact empiricalTilt_gibbs hn hn' hdeg hT hN ρ hρ ho hbad c hc hact hf
      (energy_per_vertex_vanish hn' (fun i => (hE i).2.1.trans (add_le_add_left (hexp i) 1))) hμ
  intro μ hμ
  refine ⟨empiricalTilt_gibbs hn hn' hdeg hT hN ρ hρ ho hbad c hc hact (fun i => (hE i).1)
    (energy_per_vertex_vanish hn' (fun i => (hE i).2.2.trans
      (mul_le_mul_of_nonneg_right (hexp i) (by positivity)))) hμ, ?_⟩
  intro π hπ
  exact homogeneous_atom_of_rare hL hlimact (fun i => (hE i).1) c hμ
    (hP n G z f hn hn' hreg hgraphs hhost hbad hwindow hf heig hgap) hπ

end Eigenmodes

end
end Transition.Empirical

#print axioms Transition.Empirical.no_low_occupation_atom
#print axioms Transition.Empirical.empiricalTilt_gibbs
#print axioms Transition.Empirical.eigenTiltLimitOnFixedCovers
