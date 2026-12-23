import Transition.SmallActivityMarginal

/-! Reverse leaf elimination for the finite hard-core measure. -/
namespace Transition.Local
noncomputable section
open Classical P8Hardcore Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)
    {S : Finset V} {i j : V}

/-- Subtract the occupation probability of the leaf given its parent. -/
def leafInnovation (i j : V) (X : State G) : ℝ :=
  spin G i X - theta u i * (1 - spin G j X)

/-- A leaf innovation is orthogonal to every function of the other spins. -/
theorem leaf_innovation_orthogonal (hl : Leaf G S i j) (hij : i ≠ j)
    (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (f : State G → ℝ)
    (hf : ∀ X : State G, X.val ⊆ S → ∀ h : Available G X i,
      f (insertState G X i h) = f X) :
    mean (hardCore G u) (fun X => leafInnovation G u i j X * f X) = 0 := by
  have hdenom : 1 + u i ≠ 0 := by linarith [hu i]
  calc
    _ = mean (hardCore G (prune u i j)) (fun _ => 0) := by
      apply leaf_mean G u i j hl hu hs
      · intro X hX hi
        have hj := (leaf_available G i j hl X hi.1 hX).mp hi
        unfold leafInnovation
        rw [hf X hX hi]
        simp only [spin, if_neg hi.1, if_neg hj, insertState,
          mem_insert_self, if_true, mem_insert, if_neg (show ¬ (j = i ∨ j ∈ X.val) from
            fun h => h.elim hij.symm hj), mul_zero, sub_zero, theta]
        field_simp [hdenom]
      · intro X _ hi hj
        simp [leafInnovation, spin, hi, hj]
    _ = 0 := by simp [mean]

/-- Pruning preserves the expectation of any function that does not read
the removed spin. This transports later innovations back to the original law. -/
theorem leaf_prune_preserves_test (hl : Leaf G S i j)
    (hu : ∀ k, 0 ≤ u k) (hs : Supported u S) (f : State G → ℝ)
    (hf : ∀ X : State G, X.val ⊆ S → ∀ h : Available G X i,
      f (insertState G X i h) = f X) :
    mean (hardCore G u) f = mean (hardCore G (prune u i j)) f := by
  apply leaf_mean G u i j hl hu hs
  · intro X hX hi
    rw [hf X hX hi]
    ring
  · intros
    rfl

/-- Exact weighted second moment of the unnormalized innovation. -/
theorem leaf_innovation_variance (hl : Leaf G S i j) (hij : i ≠ j)
    (hu : ∀ k, 0 ≤ u k) (hs : Supported u S) :
    mean (hardCore G u) (fun X => (leafInnovation G u i j X)^2) =
      prob G u i * (1-theta u i) := by
  let g (X : State G) := theta u i * (1-theta u i) * (1-spin G j X)
  have hdenom : 1 + u i ≠ 0 := by linarith [hu i]
  calc
    _ = mean (hardCore G (prune u i j)) g := by
      apply leaf_mean G u i j hl hu hs
      · intro X hX hi
        have hj := (leaf_available G i j hl X hi.1 hX).mp hi
        simp only [g, leafInnovation, spin, if_neg hi.1, if_neg hj, insertState,
          mem_insert_self, if_true, mem_insert, if_neg (show ¬ (j = i ∨ j ∈ X.val) from
            fun h => h.elim hij.symm hj), sub_zero, theta, mul_one]
        field_simp [hdenom]
        ring
      · intro X _ hi hj
        simp [g, leafInnovation, spin, hi, hj]
    _ = (1-prob G (prune u i j) j) * (theta u i * (1-theta u i)) := by
      have hsum : (∑ X, hardCore G (prune u i j) X * (1-spin G j X)) =
          1 - prob G (prune u i j) j := by
        change _ = 1 - ∑ X, hardCore G (prune u i j) X * spin G j X
        simp only [mul_sub, mul_one, sum_sub_distrib,
          hardCore_sum G (prune u i j) (prune_nonneg u i j hu)]
      rw [← hsum]
      unfold mean g
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun X _ => by ring
    _ = _ := by
      rw [leaf_prob G u i j hl hu hs]
      ring

/-- A sequence of genuine leaf removals with their exact marginal activities. -/
inductive LeafPruning (G : SimpleGraph V) :
    Finset V → (V → ℝ) → Finset V → (V → ℝ) → Prop
  | nil (S : Finset V) (u : V → ℝ) : LeafPruning G S u S u
  | cons {S T : Finset V} {u v : V → ℝ} {i j : V} :
      Leaf G S i j → LeafPruning G (S.erase i) (prune u i j) T v →
      LeafPruning G S u T v

omit [Fintype V] in
theorem LeafPruning.subset {T : Finset V} {v : V → ℝ} (h : LeafPruning G S u T v) :
    T ⊆ S := by
  induction h with
  | nil => exact subset_rfl
  | cons _ _ ih => exact ih.trans (erase_subset _ _)

def ReadsOnly (S : Finset V) (f : State G → ℝ) : Prop :=
  ∀ X Y : State G, X.val ∩ S = Y.val ∩ S → f X = f Y

omit [Fintype V] in
theorem ReadsOnly.insert_eq {T : Finset V} {f : State G → ℝ}
    (hf : ReadsOnly G T f) (hi : i ∉ T) (X : State G) (h : Available G X i) :
    f (insertState G X i h) = f X := by
  apply hf
  ext k
  by_cases hk : k ∈ T
  · have hki : k ≠ i := fun e => hi (e ▸ hk)
    simp [insertState, hk, hki]
  · simp [insertState, hk]

theorem LeafPruning.expectation {T : Finset V} {v : V → ℝ} (h : LeafPruning G S u T v)
    (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (f : State G → ℝ) (hf : ReadsOnly G T f) :
    mean (hardCore G u) f = mean (hardCore G v) f := by
  induction h with
  | nil => rfl
  | @cons S T u v i j hl tail ih =>
    have hsub : T ⊆ S.erase i := LeafPruning.subset G (prune u i j) tail
    have hnot : i ∉ T := fun hi => (mem_erase.mp (hsub hi)).1 rfl
    exact (leaf_prune_preserves_test G u hl hu hs f fun X _ hX =>
      hf.insert_eq G hnot X hX).trans
      (ih (prune_nonneg u i j hu) (prune_supported u i j hs) hf)

omit [Fintype V] in
theorem LeafPruning.activity_bounds {T : Finset V} {v : V → ℝ} (h : LeafPruning G S u T v)
    (hu : ∀ k, 0 ≤ u k) (hs : Supported u S) : (∀ k, 0 ≤ v k) ∧ Supported v T := by
  induction h with
  | nil => exact ⟨hu,hs⟩
  | @cons S T u v i j _ _ ih => exact ih (prune_nonneg u i j hu) (prune_supported u i j hs)

omit [Fintype V] in
theorem ReadsOnly.mono {T U : Finset V} {f : State G → ℝ}
    (hf : ReadsOnly G T f) (hTU : T ⊆ U) : ReadsOnly G U f := by
  intro X Y h
  apply hf
  ext k
  by_cases hk : k ∈ T
  · have hU := hTU hk
    have he := congrArg (fun A : Finset V => k ∈ A) h
    simpa [hk,hU] using he
  · simp [hk]

omit [Fintype V] in
theorem spin_readsOnly {T : Finset V} {k : V} (hk : k ∈ T) : ReadsOnly G T (spin G k) := by
  intro X Y h
  have he : (k ∈ X.val) = (k ∈ Y.val) := by
    simpa [hk] using congrArg (fun A : Finset V => k ∈ A) h
  simp [spin,he]

/-- Orthogonality in the original measure for a leaf innovation computed
after a genuine sequence of marginalizations. -/
theorem leaf_innovation_orthogonal_after_pruning {T : Finset V} {v : V → ℝ}
    (h : LeafPruning G S u T v) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (hl : Leaf G T i j) (hj : j ∈ T) (hij : i ≠ j)
    (f : State G → ℝ) (hf : ReadsOnly G (T.erase i) f) :
    mean (hardCore G u) (fun X => leafInnovation G v i j X * f X) = 0 := by
  have hreads : ReadsOnly G T (fun X => leafInnovation G v i j X * f X) := by
    intro X Y hXY
    dsimp only [leafInnovation]
    rw [spin_readsOnly G hl.1 X Y hXY, spin_readsOnly G hj X Y hXY,
      (hf.mono G (erase_subset i T)) _ _ hXY]
  obtain ⟨hv, hsupport⟩ := h.activity_bounds G u hu hs
  rw [h.expectation G u hu hs _ hreads]
  exact leaf_innovation_orthogonal G v hl hij hv hsupport f
    (fun X _ hX => hf.insert_eq G (not_mem_erase i T) X hX)

theorem leaf_prob_after_pruning {T : Finset V} {v : V → ℝ}
    (h : LeafPruning G S u T v) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (hl : Leaf G T i j) (hj : j ∈ T) (hij : i ≠ j) :
    prob G u i = theta v i * (1 - prob G u j) := by
  have hi := h.expectation G u hu hs (spin G i) (spin_readsOnly G hl.1)
  have hj' := h.expectation G u hu hs (spin G j) (spin_readsOnly G hj)
  change prob G u i = prob G v i at hi
  change prob G u j = prob G v j at hj'
  obtain ⟨hv, hsupport⟩ := h.activity_bounds G u hu hs
  rw [hi, hj', leaf_prob G v i j hl hv hsupport, ← leaf_other G v i j hl hv hsupport hij.symm]

end
end Transition.Local

#print axioms Transition.Local.leaf_innovation_orthogonal
#print axioms Transition.Local.leaf_prune_preserves_test
#print axioms Transition.Local.leaf_innovation_variance
#print axioms Transition.Local.LeafPruning.expectation
#print axioms Transition.Local.leaf_innovation_orthogonal_after_pruning
#print axioms Transition.Local.leaf_prob_after_pruning
