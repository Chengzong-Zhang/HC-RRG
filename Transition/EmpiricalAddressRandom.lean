import Transition.EmpiricalAddressShuffle
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod

namespace Transition.Empirical.Address

open Classical Finset Filter Band P8Hardcore MeasureTheory ProbabilityTheory
noncomputable section

variable {q : ℕ}

instance (v : Address q) : MeasurableSpace (PermutationAt q v) := ⊤
instance (v : Address q) : MeasurableSingletonClass (PermutationAt q v) := ⟨fun _ => trivial⟩

def permutationLaw (v : Address q) : Measure (PermutationAt q v) := uniformOn Set.univ

instance (v : Address q) : IsProbabilityMeasure (permutationLaw v) :=
  uniformOn_isProbabilityMeasure Set.finite_univ ⟨Equiv.refl _, Set.mem_univ _⟩

/-- Independent uniform bijections at the initial root and at all later
addresses. Distinct addresses keep distinct coordinates even if their
images in the finite graph coincide. -/
def shuffleLaw (q : ℕ) : Measure (Shuffle q) := Measure.infinitePi permutationLaw

instance : IsProbabilityMeasure (shuffleLaw q) := by
  unfold shuffleLaw
  infer_instance

def fillShuffle (S : Finset (Address q)) (σ : ∀ v : S, PermutationAt q v.val) : Shuffle q :=
  fun v => if h : v ∈ S then σ ⟨v, h⟩ else Equiv.refl _

theorem shuffle_fill_eq (S : Finset (Address q)) {v : Address q}
    (hv : shuffleRead v ⊆ S) (σ : Shuffle q) :
    shuffle (fillShuffle S (S.restrict σ)) v = shuffle σ v := by
  apply shuffle_agrees
  intro w hw
  exact dif_pos (hv hw)

theorem shuffled_vertex_measurable {n : ℕ} [MeasurableSpace (Fin n)]
    (ρ : Fin n → Address q → Fin n) (v : Address q)
    [MeasurableSingletonClass (Fin n)] :
    Measurable (fun w : Shuffle q × Fin n => ρ w.2 (shuffle w.1 v)) := by
  let S := shuffleRead v
  let f (p : (∀ j : S, PermutationAt q j.val) × Fin n) := ρ p.2 (shuffle (fillShuffle S p.1) v)
  have hf : Measurable f := measurable_of_finite _
  have hm := hf.comp ((Finset.measurable_restrict S).comp measurable_fst |>.prodMk measurable_snd)
  have he : (fun w : Shuffle q × Fin n => ρ w.2 (shuffle w.1 v)) =
      f ∘ fun w => (S.restrict w.1, w.2) := by
    funext w
    simp only [Function.comp_apply, f, shuffle_fill_eq S (Subset.refl S)]
  exact he.symm ▸ hm

/-- The empirical law samples a uniform host root and fresh forward
permutations independently. -/
def fullyRandomCover {n : ℕ} {G : Graph n} (hn : 0 < n)
    (ρ : Fin n → Address q → Fin n)
    (hρ : ∀ j, Covers neighbor G (ρ j)) (ho : ∀ j, ρ j root = j) (s : Fin n → Bool) :
    RandomCover (neighbor (q := q)) root G s := by
  letI : MeasurableSpace (Fin n) := ⊤
  letI : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩
  let μ : Measure (Fin n) := uniformOn Set.univ
  letI : IsProbabilityMeasure μ :=
    uniformOn_isProbabilityMeasure Set.finite_univ ⟨⟨0, hn⟩, Set.mem_univ _⟩
  let p := fun w : Shuffle q × Fin n => ρ w.2 ∘ shuffle w.1
  refine ⟨Shuffle q × Fin n, inferInstance, (shuffleLaw q).prod μ, inferInstance, p,
    Eventually.of_forall (fun w => shuffled_cover (hρ w.2) w.1), ?_, ?_, ?_⟩
  · intro j
    exact measurable_snd (measurableSet_singleton j)
      |> fun hh => by simpa only [Set.preimage, p, Function.comp_apply, shuffle, ho] using hh
  · intro j
    have he : {w : Shuffle q × Fin n | p w root = j} = Set.univ ×ˢ {j} := by
      ext w
      simp [p, shuffle, ho]
    rw [he, Measure.prod_prod, measure_univ, one_mul]
    unfold μ
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.toReal_div]
    simp
  · intro S a
    change MeasurableSet ((fun w : Shuffle q × Fin n => readSpin S (s ∘ p w)) ⁻¹' {a})
    exact (measurable_pi_lambda _ fun j : S =>
      ((measurable_of_finite s).comp (shuffled_vertex_measurable ρ j.val)))
      (measurableSet_singleton a)

def coverCoordinates (S : Finset (Address q)) : Finset (Address q) :=
  S.biUnion shuffleRead

def finiteShuffleLaw (R : Finset (Address q)) :
    Measure (∀ v : R, PermutationAt q v.val) :=
  Measure.pi fun v => permutationLaw v.val

instance (R : Finset (Address q)) : IsProbabilityMeasure (finiteShuffleLaw R) := by
  unfold finiteShuffleLaw
  infer_instance

theorem shuffleLaw_finite (R : Finset (Address q)) :
    (shuffleLaw q).map R.restrict = finiteShuffleLaw R :=
  Measure.infinitePi_map_restrict _

def finiteShuffleWeight {R : Finset (Address q)} (w : ∀ v : R, PermutationAt q v.val) : ℝ :=
  (finiteShuffleLaw R).real {w}

theorem finiteShuffleWeight_probability (R : Finset (Address q)) :
    IsProbability (finiteShuffleWeight (R := R)) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  have h := integral_fintype (μ := finiteShuffleLaw R)
    (fun _ => (1 : ℝ)) (integrable_const 1)
  simpa only [integral_const, measureReal_univ_eq_one, one_smul, smul_eq_mul, mul_one,
    finiteShuffleWeight] using h.symm

theorem fullyRandomCover_integral_on {n : ℕ} {G : Graph n} (hn : 0 < n)
    (ρ : Fin n → Address q → Fin n)
    (hρ : ∀ j, Covers neighbor G (ρ j)) (ho : ∀ j, ρ j root = j) (s : Fin n → Bool)
    (S : Finset (Address q)) (F : (↑S → Bool) → ℝ) {R : Finset (Address q)}
    (hR : coverCoordinates S ⊆ R) :
    let c := fullyRandomCover hn ρ hρ ho s
    (∫ w, F (readSpin S (s ∘ c.proj w)) ∂c.law) =
      mean (finiteShuffleWeight (R := R)) (fun w =>
        (∑ j : Fin n, F (readSpin S (s ∘ ρ j ∘ shuffle (fillShuffle R w)))) / n) := by
  intro c
  letI : MeasurableSpace (Fin n) := ⊤
  letI : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩
  let μ : Measure (Fin n) := uniformOn Set.univ
  letI : IsProbabilityMeasure μ :=
    uniformOn_isProbabilityMeasure Set.finite_univ ⟨⟨0, hn⟩, Set.mem_univ _⟩
  let F' (w : Shuffle q × Fin n) := F (readSpin S (s ∘ ρ w.2 ∘ shuffle w.1))
  have hm : Measurable F' := (measurable_of_finite F).comp
    (measurable_pi_lambda _ fun j : S => (measurable_of_finite s).comp
      (shuffled_vertex_measurable ρ j.val))
  have hF' : Integrable F' ((shuffleLaw q).prod μ) := by
    let M := ∑ x, ‖F x‖
    refine (integrable_const M).mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    exact single_le_sum (f := fun x => ‖F x‖) (fun x _ => norm_nonneg _)
      (mem_univ (readSpin S (s ∘ ρ w.2 ∘ shuffle w.1)))
  change (∫ w, F' w ∂(shuffleLaw q).prod μ) = _
  rw [integral_prod F' hF']
  let H (w : ∀ v : R, PermutationAt q v.val) :=
    (∑ j : Fin n, F (readSpin S (s ∘ ρ j ∘ shuffle (fillShuffle R w)))) / (n : ℝ)
  have hH (σ : Shuffle q) :
      (∫ j, F' (σ, j) ∂μ) = H (R.restrict σ) := by
    have he (j : Fin n) : readSpin S (s ∘ ρ j ∘ shuffle (fillShuffle R (R.restrict σ))) =
        readSpin S (s ∘ ρ j ∘ shuffle σ) := by
      funext v
      have hv : shuffleRead v.val ⊆ R := fun i hi => hR (mem_biUnion.mpr ⟨v.val, v.property, hi⟩)
      exact congrArg (s ∘ ρ j) (shuffle_fill_eq R hv σ)
    unfold H
    simp only [he]
    rw [integral_fintype _ Integrable.of_finite]
    have hp (j : Fin n) : μ.real {j} = 1 / (n : ℝ) := by
      unfold μ Measure.real
      rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.toReal_div]
      simp
    simp only [hp, smul_eq_mul, ← mul_sum, one_div, inv_mul_eq_div, F', ← sum_div]
  simp_rw [hH]
  rw [show (∫ w, H (R.restrict w) ∂shuffleLaw q) = ∫ w, H w ∂finiteShuffleLaw R from
    integral_restrict_infinitePi permutationLaw (measurable_of_finite H).aestronglyMeasurable]
  rw [integral_fintype _ Integrable.of_finite]
  simp only [mean, finiteShuffleWeight, smul_eq_mul, H]

theorem fullyRandomCover_integral {n : ℕ} {G : Graph n} (hn : 0 < n)
    (ρ : Fin n → Address q → Fin n)
    (hρ : ∀ j, Covers neighbor G (ρ j)) (ho : ∀ j, ρ j root = j) (s : Fin n → Bool)
    (S : Finset (Address q)) (F : (↑S → Bool) → ℝ) :
    let c := fullyRandomCover hn ρ hρ ho s
    let R := coverCoordinates S
    (∫ w, F (readSpin S (s ∘ c.proj w)) ∂c.law) =
      mean (finiteShuffleWeight (R := R)) (fun w =>
        (∑ j : Fin n, F (readSpin S (s ∘ ρ j ∘ shuffle (fillShuffle R w)))) / n) :=
  fullyRandomCover_integral_on hn ρ hρ ho s S F (Subset.refl _)

end
end Transition.Empirical.Address

#print axioms Transition.Empirical.Address.fullyRandomCover
