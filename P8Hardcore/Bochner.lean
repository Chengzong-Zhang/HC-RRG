import P8Hardcore.Energy

namespace P8Hardcore
noncomputable section
open Classical

variable {V : Type*} (G : SimpleGraph V)

theorem available_iff_neighbors (X : State G) (i : V) :
    Available G X i ↔ i ∉ X.val ∧ ∀ j ∈ X.val, ¬ G.Adj i j := by
  constructor
  · rintro ⟨hi, hI⟩
    refine ⟨hi, fun j hj => ?_⟩
    apply ((SimpleGraph.isIndepSet_iff G).mp hI) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hj)
    exact fun h => hi (h ▸ hj)
  · rintro ⟨hi, hn⟩
    refine ⟨hi, (SimpleGraph.isIndepSet_iff G).mpr ?_⟩
    intro a ha b hb hab
    change a ∈ insert i X.val at ha
    change b ∈ insert i X.val at hb
    rcases Finset.mem_insert.mp ha with rfl | haX
    · rcases Finset.mem_insert.mp hb with rfl | hbX
      · exact (hab rfl).elim
      · exact hn b hbX
    · rcases Finset.mem_insert.mp hb with rfl | hbX
      · exact fun h => hn a haX h.symm
      · exact (SimpleGraph.isIndepSet_iff G).mp X.property haX hbX hab

theorem available_insert_iff (X : State G) (i j : V) (hi : Available G X i) :
    Available G (insertState G X i hi) j ↔ j ≠ i ∧ ¬G.Adj j i ∧ Available G X j := by
  rw [available_iff_neighbors, available_iff_neighbors]
  constructor
  · rintro ⟨hj, hn⟩
    exact ⟨fun h => hj (h ▸ Finset.mem_insert_self i X.val),
      hn i (Finset.mem_insert_self _ _),
      fun h => hj (Finset.mem_insert_of_mem h), fun a ha => hn a (Finset.mem_insert_of_mem ha)⟩
  · rintro ⟨hji, hni, hj, hn⟩
    refine ⟨fun h => (Finset.mem_insert.mp h).elim hji hj, ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hni
    · exact hn a ha

theorem available_erase_iff (X : State G) (i j : V) (hij : i ≠ j) (hn : ¬G.Adj i j) :
    Available G (eraseState G X j) i ↔ Available G X i := by
  rw [available_iff_neighbors, available_iff_neighbors]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨fun hm => hi (Finset.mem_erase.mpr ⟨hij, hm⟩), ?_⟩
    intro a ha
    by_cases he : a = j
    · rwa [he]
    · exact h a (Finset.mem_erase.mpr ⟨he, ha⟩)
  · rintro ⟨hi, h⟩
    exact ⟨fun hm => hi (Finset.mem_of_mem_erase hm), fun a ha => h a (Finset.mem_of_mem_erase ha)⟩

private theorem insertState_comm (X : State G) (i j : V) (hi : Available G X i)
    (hj : Available G X j) (hji : Available G (insertState G X i hi) j)
    (hij : Available G (insertState G X j hj) i) :
    insertState G (insertState G X i hi) j hji =
      insertState G (insertState G X j hj) i hij :=
  Subtype.ext (Finset.insert_comm _ _ _)

private theorem erase_insertState_comm (X : State G) (i j : V) (hij : i ≠ j)
    (hi : Available G X i) (herase : Available G (eraseState G X j) i) :
    eraseState G (insertState G X i hi) j =
      insertState G (eraseState G X j) i herase :=
  Subtype.ext (Finset.erase_insert_of_ne hij)

/-- The birth gradient is zero where insertion is illegal. -/
def birthGradient (f : State G → ℝ) (i : V) (X : State G) : ℝ :=
  if hi : Available G X i then f (insertState G X i hi) - f X else 0

def siteRate (u : V → ℝ) (f : State G → ℝ) (j : V) (X : State G) : ℝ :=
  if j ∈ X.val then f X - f (eraseState G X j) else -u j * birthGradient G f j X

variable [Fintype V]

private theorem negativeGenerator_sum_rates (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (f : State G → ℝ) (X : State G) :
    negativeGenerator G u f X = ∑ j, siteRate G u f j X := by
  rw [negativeGenerator_rates G u hu]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ X.val
  · simp [siteRate, hj]
  · by_cases h : Available G X j
    · simp only [siteRate, hj, if_false, birthGradient, dif_pos h]
      ring
    · simp [siteRate, hj, birthGradient, h]

omit [Fintype V] in
theorem siteRate_insert_difference (u : V → ℝ) (f : State G → ℝ)
    (X : State G) (i j : V) (hi : Available G X i) :
    siteRate G u f j (insertState G X i hi) - siteRate G u f j X =
      if i = j then (1 + u i) * birthGradient G f i X
      else if G.Adj i j then u j * birthGradient G f j X
      else siteRate G u (birthGradient G f i) j X := by
  let Y := insertState G X i hi
  change siteRate G u f j Y - siteRate G u f j X = _
  have hg : birthGradient G f i X = f Y - f X := dif_pos hi
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    unfold siteRate
    rw [if_pos (show i ∈ Y.val from Finset.mem_insert_self _ _), if_neg hi.1,
      show eraseState G Y i = X from eraseState_insert G i X hi, hg]
    ring
  · have hjY : j ∈ Y.val ↔ j ∈ X.val := by simp [Y, insertState, Ne.symm he]
    by_cases hn : G.Adj i j
    · have hj : j ∉ X.val := fun hm => (available_iff_neighbors G X i).mp hi |>.2 j hm hn
      have ha : ¬Available G Y j := fun h => (available_insert_iff G X i j hi).mp h |>.2.1 hn.symm
      rw [if_neg he, if_pos hn]
      unfold siteRate
      rw [if_neg (mt hjY.mp hj), if_neg hj, show birthGradient G f j Y = 0 from dif_neg ha]
      ring
    · have hnj : ¬G.Adj j i := fun h => hn h.symm
      have hv : Available G Y j ↔ Available G X j := by
        simp [Y, available_insert_iff G X i j hi, Ne.symm he, hnj]
      rw [if_neg he, if_neg hn]
      unfold siteRate
      by_cases hj : j ∈ X.val
      · have herase := (available_erase_iff G X i j he hn).mpr hi
        rw [if_pos (hjY.mpr hj), if_pos hj, if_pos hj, erase_insertState_comm G X i j he hi herase]
        simp only [birthGradient, dif_pos hi, dif_pos herase]
        ring
      · rw [if_neg (mt hjY.mp hj), if_neg hj, if_neg hj]
        by_cases ha : Available G X j
        · have hY := hv.mpr ha
          have hAi := (available_insert_iff G X j i ha).mpr ⟨he, hn, hi⟩
          rw [show birthGradient G f j Y = f (insertState G Y j hY) - f Y from dif_pos hY]
          simp only [birthGradient, dif_pos hi, dif_pos ha, dif_pos hAi]
          rw [insertState_comm G X i j hi ha hY hAi]
          ring
        · rw [show birthGradient G f j Y = 0 from dif_neg (fun h => ha (hv.mp h))]
          simp [birthGradient, ha]

/-- The diagonal term in the second-difference identity. -/
def diagonalBirthEnergy (u : V → ℝ) (f : State G → ℝ) : ℝ :=
  ∑ X, hardCore G u X * ∑ i, (1 + u i) * u i * (birthGradient G f i X)^2

/-- The adjacency term counts both orientations of each edge. -/
def adjacentBirthEnergy (u : V → ℝ) (f : State G → ℝ) : ℝ :=
  ∑ X, hardCore G u X * ∑ i, ∑ j, if G.Adj i j then
    u i * u j * (birthGradient G f i X * birthGradient G f j X) else 0

/-- Away from a site's closed neighborhood the iterated birth gradient is the
four-term second difference. Illegal insertions contribute zero. -/
def secondDifferenceEnergy (u : V → ℝ) (f : State G → ℝ) : ℝ :=
  ∑ X, hardCore G u X * ∑ i, ∑ j, if i ≠ j ∧ ¬G.Adj i j then
    u i * u j * (birthGradient G (birthGradient G f i) j X)^2 else 0

theorem secondDifferenceEnergy_nonneg (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (f : State G → ℝ) : 0 ≤ secondDifferenceEnergy G u f :=
  Finset.sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le <|
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split
      · exact mul_nonneg (mul_nonneg (hu i).le (hu j).le) (sq_nonneg _)
      · rfl

omit [Fintype V] in
theorem mixed_birthGradient_formula (f : State G → ℝ) (X : State G) (i j : V)
    (hij : i ≠ j) (hn : ¬G.Adj i j) (hj : Available G X j) :
    birthGradient G (birthGradient G f i) j X =
      if hi : Available G X i then
        f (insertState G (insertState G X j hj) i
          ((available_insert_iff G X j i hj).mpr ⟨hij, hn, hi⟩)) -
            f (insertState G X j hj) - (f (insertState G X i hi) - f X)
      else 0 := by
  rw [show birthGradient G (birthGradient G f i) j X =
    birthGradient G f i (insertState G X j hj) - birthGradient G f i X from dif_pos hj]
  by_cases hi : Available G X i
  · have hI := (available_insert_iff G X j i hj).mpr ⟨hij, hn, hi⟩
    simp only [birthGradient, dif_pos hi, dif_pos hI]
  · have hI : ¬Available G (insertState G X j hj) i :=
      fun h => hi ((available_insert_iff G X j i hj).mp h).2.2
    simp only [birthGradient, dif_neg hi, dif_neg hI, sub_self]

private theorem site_rate_energy (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (g : State G → ℝ) (j : V) :
    (∑ X, hardCore G u X * (g X * siteRate G u g j X)) =
      ∑ X, hardCore G u X * (u j * (birthGradient G g j X)^2) := by
  let μ := hardCore G u
  let K := siteKernel G u j
  have hr (X : State G) :
      siteRate G u g j X = (1 + u j) * (g X - step K g X) := by
    rw [site_generator_rates G u hu g X j]
    by_cases hj : j ∈ X.val
    · simp [siteRate, hj]
    · by_cases h : Available G X j
      · simp only [siteRate, hj, if_false, birthGradient, dif_pos h]
        ring
      · simp [siteRate, hj, birthGradient, h]
  have hscale : 1 + u j ≠ 0 := by have := hu j; positivity
  calc
    _ = (1 + u j) * mean μ (fun X => g X * (g X - step K g X)) := by
      simp only [mean, Finset.mul_sum, hr]
      exact Finset.sum_congr rfl fun X _ => by ring
    _ = _ := by
      dsimp only [μ, K]
      rw [site_birth_bilinear G u hu, ← mul_div_assoc, mul_div_cancel_left₀ _ hscale]
      apply Finset.sum_congr rfl
      intro X _
      by_cases h : Available G X j <;> simp [birthGradient, h, pow_two]

private theorem state_pair_sum_swap (μ : State G → ℝ)
    (F : State G → V → V → ℝ) :
    (∑ X, μ X * ∑ i, ∑ j, F X i j) = ∑ i, ∑ j, ∑ X, μ X * F X i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem commuting_rate_energy (u : V → ℝ) (hu : ∀ v, 0 < u v) (f : State G → ℝ) :
    (∑ X, hardCore G u X * ∑ i, ∑ j, if i ≠ j ∧ ¬G.Adj i j then
        u i * (birthGradient G f i X * siteRate G u (birthGradient G f i) j X) else 0) =
      secondDifferenceEnergy G u f := by
  unfold secondDifferenceEnergy
  rw [state_pair_sum_swap G, state_pair_sum_swap G]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≠ j ∧ ¬G.Adj i j
  · simp only [if_pos h]
    calc
      _ = u i * (∑ X, hardCore G u X *
          (birthGradient G f i X * siteRate G u (birthGradient G f i) j X)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun X _ => by ring
      _ = u i * (∑ X, hardCore G u X * (u j * (birthGradient G (birthGradient G f i) j X)^2)) :=
        congrArg (u i * ·) (site_rate_energy G u hu (birthGradient G f i) j)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun X _ => by ring
  · simp [h]

/-- The hard-core Bochner identity with nonuniform activities. -/
theorem bochner_identity (u : V → ℝ) (hu : ∀ v, 0 < u v) (f : State G → ℝ) :
    normSq (hardCore G u) (negativeGenerator G u f) =
      diagonalBirthEnergy G u f + secondDifferenceEnergy G u f + adjacentBirthEnergy G u f := by
  let g := birthGradient G f
  have hpair (X : State G) (i j : V) :
      (if hi : Available G X i then
        u i * (g i X * (siteRate G u f j (insertState G X i hi) - siteRate G u f j X)) else 0) =
      (if i = j then (1 + u i) * u i * (g i X)^2 else 0) +
      (if i ≠ j ∧ ¬G.Adj i j then u i * (g i X * siteRate G u (g i) j X) else 0) +
      (if G.Adj i j then u i * u j * (g i X * g j X) else 0) := by
    by_cases hi : Available G X i
    · rw [dif_pos hi, siteRate_insert_difference G u f X i j hi]
      by_cases he : i = j
      · subst j
        simp [g]
        ring
      · by_cases h : G.Adj i j
        · simp [he, h, g]
          ring
        · simp [he, h, g]
    · have hg : g i X = 0 := dif_neg hi
      simp [hi, hg]
  have hlocal (X : State G) :
      (∑ i, if hi : Available G X i then
        u i * ((negativeGenerator G u f (insertState G X i hi) - negativeGenerator G u f X) *
          (f (insertState G X i hi) - f X)) else 0) =
      ∑ i, ∑ j, (if hi : Available G X i then
        u i * (g i X * (siteRate G u f j (insertState G X i hi) - siteRate G u f j X)) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Available G X i
    · rw [dif_pos hi, negativeGenerator_sum_rates G u hu, negativeGenerator_sum_rates G u hu,
        ← Finset.sum_sub_distrib]
      simp only [dif_pos hi, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [show g i X = f (insertState G X i hi) - f X from dif_pos hi]
      ring
    · simp [hi]
  have hform :
      normSq (hardCore G u) (negativeGenerator G u f) =
        ∑ X, hardCore G u X * ∑ i, ∑ j, (if hi : Available G X i then
          u i * (g i X * (siteRate G u f j (insertState G X i hi) - siteRate G u f j X)) else 0) := by
    simp only [normSq, pow_two, generator_integration_by_parts G u hu, birthBilinear, hlocal]
  rw [hform]
  simp only [hpair, Finset.sum_add_distrib, mul_add, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [commuting_rate_energy G u hu f]
  simp only [diagonalBirthEnergy, adjacentBirthEnergy, Finset.sum_ite_eq, Finset.mem_univ, if_true, g]

theorem birthEnergy_le_diagonal (u : V → ℝ) (hu : ∀ v, 0 < u v) (f : State G → ℝ) :
    birthEnergy G u f ≤ diagonalBirthEnergy G u f := by
  unfold birthEnergy diagonalBirthEnergy
  apply Finset.sum_le_sum
  intro X _
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : Available G X i
  · simp only [birthGradient, dif_pos hi]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := hu i
    nlinarith [sq_nonneg (u i)]
  · simp [birthGradient, hi]

/-- The lower bound on the signed edge term needed after local averaging. -/
def AdjacentEnergyBound (u : V → ℝ) : Prop :=
  ∀ f, -(birthEnergy G u f + secondDifferenceEnergy G u f) / 2 ≤ adjacentBirthEnergy G u f

theorem generator_estimate_of_adjacent_bound (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (h : AdjacentEnergyBound G u) : GeneratorEstimate G u := by
  intro f
  rw [bochner_identity G u hu]
  linarith [h f, birthEnergy_le_diagonal G u hu f, secondDifferenceEnergy_nonneg G u hu f]

end
end P8Hardcore
