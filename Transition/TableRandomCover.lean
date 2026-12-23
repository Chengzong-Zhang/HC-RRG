import Transition.EmpiricalAddressRandom
import Transition.SmallActivityBridgeMarginal

namespace Transition.Table

open Classical P8Hardcore Finset Filter Band Empirical Address MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ}

abbrev CoverSeed (R : Finset (Address q)) (m : ℕ) :=
  (∀ v : R, PermutationAt q v.val) × Fin m

def finiteCoverWeight {R : Finset (Address q)} {m : ℕ} (w : CoverSeed R m) : ℝ :=
  finiteShuffleWeight w.1 / m

def finiteCoverProj {R : Finset (Address q)} {m : ℕ}
    (ρ : Fin m → Address q → Fin m) (w : CoverSeed R m) : Address q → Fin m :=
  ρ w.2 ∘ shuffle (fillShuffle R w.1)

theorem finiteCover_average {R : Finset (Address q)} {m : ℕ} (f : CoverSeed R m → ℝ) :
    mean finiteCoverWeight f = mean finiteShuffleWeight
      (fun σ => (∑ j : Fin m, f (σ, j)) / m) := by
  unfold mean finiteCoverWeight
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  dsimp only
  rw [← mul_div_assoc, mul_sum]
  simp only [div_mul_eq_mul_div, sum_div]

theorem finiteCover_probability {R : Finset (Address q)} {m : ℕ} (hm : 0 < m) :
    IsProbability (finiteCoverWeight (R := R) (m := m)) := by
  have hp := finiteShuffleWeight_probability R
  refine ⟨fun _ => div_nonneg (hp.1 _) (Nat.cast_nonneg _), ?_⟩
  have hsum : (∑ w : CoverSeed R m, finiteCoverWeight w) =
      mean finiteCoverWeight (fun _ : CoverSeed R m => 1) := by simp [mean]
  rw [hsum]
  rw [finiteCover_average]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self hm', mean, hp.2]

theorem finiteCover_uniform {R : Finset (Address q)} {m : ℕ}
    (ρ : Fin m → Address q → Fin m) (ho : ∀ j, ρ j root = j) :
    Uniform (finiteCoverWeight (R := R)) (finiteCoverProj ρ) root := by
  intro f
  rw [finiteCover_average]
  simp only [finiteCoverProj, Function.comp_apply, shuffle, ho, mean, ← sum_mul,
    (finiteShuffleWeight_probability R).2, one_mul]

theorem finiteCover_covers {R : Finset (Address q)} {m : ℕ} {G : Graph m}
    (ρ : Fin m → Address q → Fin m) (hρ : ∀ j, Covers neighbor G (ρ j))
    (w : CoverSeed R m) : Covers neighbor G (finiteCoverProj ρ w) :=
  shuffled_cover (hρ w.2) (fillShuffle R w.1)

theorem finiteCover_integral {R : Finset (Address q)} {m : ℕ} {G : Graph m} (hm : 0 < m)
    (ρ : Fin m → Address q → Fin m) (hρ : ∀ j, Covers neighbor G (ρ j))
    (ho : ∀ j, ρ j root = j) (s : Fin m → Bool)
    (S : Finset (Address q)) (F : (↑S → Bool) → ℝ) (hR : coverCoordinates S ⊆ R) :
    let c := fullyRandomCover hm ρ hρ ho s
    (∫ w, F (readSpin S (s ∘ c.proj w)) ∂c.law) =
      mean finiteCoverWeight (fun w => F (readSpin S (s ∘ finiteCoverProj (R := R) ρ w))) := by
  rw [finiteCover_average]
  exact fullyRandomCover_integral_on hm ρ hρ ho s S F hR

theorem coverSeed_exhaustion (q : ℕ) :
    ∃ R : ℕ → Finset (Address q), ∀ S : Finset (Address q), ∀ᶠ i in atTop, S ⊆ R i := by
  letI : Encodable (Address q) := Encodable.ofCountable _
  let decode (j : ℕ) := (Encodable.decode j).getD (root : Address q)
  refine ⟨fun i => (Finset.range i).image decode, fun S => ?_⟩
  filter_upwards [eventually_gt_atTop (S.sup Encodable.encode)] with i hi
  intro v hv
  exact mem_image.mpr ⟨Encodable.encode v, mem_range.mpr ((le_sup hv).trans_lt hi), by simp [decode]⟩

theorem randomCover_freq_integral {V : Type} {d m : ℕ} {N : V → Fin d → V}
    {o : V} {G : Graph m} {s : Fin m → Bool} (c : RandomCover N o G s)
    (S : Finset V) (x : ↑S → Bool) :
    c.freq S x = ∫ w, atom x (s ∘ c.proj w) ∂c.law := by
  letI := c.space
  have he : (fun w => atom x (s ∘ c.proj w)) =
      {w | readSpin S (s ∘ c.proj w) = x}.indicator (fun _ => (1 : ℝ)) := by
    funext w
    simp [atom, Set.indicator]
  rw [he, integral_indicator (c.cylinder S x), setIntegral_const, smul_eq_mul, mul_one]
  rfl

section SpinLimit

attribute [local instance high] Small.stateFintype
open Spread Local

variable {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
    {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}

/-- A limit of the finite table samples has exactly the spin marginal
specified by convergence in probability of the full random covering.
The finite projection agrees with every fixed cylinder eventually. -/
theorem finiteCover_limit_spins {S : ℕ → Finset (Address q)}
    (hS : ∀ A : Finset (Address q), ∀ᶠ i in atTop, A ⊆ S i)
    (hn : ∀ i, 0 < n i) (hv : ∀ i, 0 < v i)
    (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
    (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j)
    (hR : ∀ i, normSq (law (G i) (v i)) (R i) = 1)
    {μ : Measure (Address q → Bool)} [IsProbabilityMeasure μ]
    (hspin : ∀ (A : Finset (Address q)) (x : ↑A → Bool),
      InTiltProbability G v R
        (fun i X => (fullyRandomCover (hn i) (ρ i) (hρ i) (ho i)
          (fun j => decide (j ∈ X.val))).freq A x)
        (μ.real {w | readSpin A w = x}))
    {ν : Measure (Record (Address q))} [IsProbabilityMeasure ν]
    (hDraw : DrawLimit G v g R
      (fun i => finiteCoverWeight (R := S i))
      (fun i => finiteCoverProj (R := S i) (ρ i)) id ν) :
    ν.map spins = μ := by
  have hs := (spins_continuous (V := Address q)).measurable
  letI := isProbabilityMeasure_map (μ := ν) hs.aemeasurable
  let P (A : Finset (Address q)) := μ.map (A.restrict (π := fun _ => Bool))
  apply IsProjectiveLimit.unique (P := P) _ (fun _ => rfl)
  intro A
  apply Measure.ext_of_singleton
  intro x
  have hm : Measurable (readSpin A) := measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  have hx : MeasurableSet {w : Address q → Bool | readSpin A w = x} := read_measurable A x
  change ((ν.map spins).map (readSpin A)) {x} = (μ.map (readSpin A)) {x}
  rw [Measure.map_apply hm (measurableSet_singleton x), Measure.map_apply hm (measurableSet_singleton x)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let f := atom x
  have hf : Continuous f :=
    (continuous_of_discreteTopology : Continuous (fun y : ↑A → Bool => if y = x then (1 : ℝ) else 0)).comp
      (continuous_pi fun (j : ↑A) => continuous_apply j.val)
  have hb (w : Address q → Bool) : 0 ≤ f w ∧ f w ≤ 1 := by
    unfold f atom
    split <;> norm_num
  let c i (X : State (G i)) :=
    fullyRandomCover (hn i) (ρ i) (hρ i) (ho i) (fun j => decide (j ∈ X.val))
  have hFreq i (X : State (G i)) : 0 ≤ (c i X).freq A x ∧ (c i X).freq A x ≤ 1 := by
    letI := (c i X).prob
    exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hMass : 0 ≤ μ.real {w | readSpin A w = x} ∧ μ.real {w | readSpin A w = x} ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hAvg := mean_of_inTilt hv hR hFreq hMass (hspin A x)
  have hEq : ∀ᶠ i in atTop,
      mean (tilted (G i) (fun _ => v i) (R i)) (fun X => (c i X).freq A x) =
      mean (weights (G i) (v i) (R i) (finiteCoverWeight (R := S i)))
        (fun w => f (spins (draw (G i) (g i) (R i) (finiteCoverProj (ρ i)) w))) := by
    filter_upwards [hS (coverCoordinates A)] with i hi
    have havg := average_weights (G i) (v i) (R i) (finiteCoverWeight (R := S i))
      (fun w => f (spins (draw (G i) (g i) (R i) (finiteCoverProj (ρ i)) w)))
    simp_rw [Small.stateFintype_eq] at havg
    rw [havg]
    apply congrArg (mean (tilted (G i) (fun _ => v i) (R i)))
    funext X
    rw [randomCover_freq_integral]
    exact finiteCover_integral (hn i) (ρ i) (hρ i) (ho i) (fun j => decide (j ∈ X.val))
      A (fun y => if y = x then 1 else 0) hi
  have hAvg' := hAvg.congr' hEq
  have hDraw' := hDraw _ (hf.comp spins_continuous)
  simp_rw [id_eq, Small.stateFintype_eq] at hDraw'
  have hFinal := tendsto_nhds_unique hDraw' hAvg'
  have hIntegral : (∫ w, f w ∂ν.map spins) = ((ν.map spins) {w | readSpin A w = x}).toReal := by
    have he : f = {w | readSpin A w = x}.indicator (fun _ => (1 : ℝ)) := by
      funext w
      simp [f, atom, Set.indicator]
    rw [he, integral_indicator hx, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [integral_map hs.aemeasurable hf.measurable.aestronglyMeasurable] at hIntegral
  exact hIntegral.symm.trans hFinal

end SpinLimit

end
end Transition.Table

#print axioms Transition.Table.finiteCover_integral
#print axioms Transition.Table.finiteCover_limit_spins
