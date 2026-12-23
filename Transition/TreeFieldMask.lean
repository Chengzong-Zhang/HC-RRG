import P8Hardcore.Model
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Lean.Elab.Tactic.Omega

namespace Transition.TreeField

open Classical Finset P8Hardcore

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A reveal edge adds exactly one occupied vertex to the mask. -/
def maskCover (X Y : State G) : Prop := X.val ⊆ Y.val ∧ Y.val.card = X.val.card + 1

def maskEdge (X Y : State G) : ℝ := if maskCover G X Y then 1 else 0

omit [Fintype V] in
theorem maskCover_insert (X : State G) (i : V) (hi : Available G X i) :
    maskCover G X (insertState G X i hi) := by
  refine ⟨subset_insert _ _, ?_⟩
  exact card_insert_of_not_mem hi.1

omit [Fintype V] in
private theorem nonempty_cover_sdiff {X Y : State G} (h : maskCover G X Y) :
    (Y.val \ X.val).Nonempty := by
  apply card_pos.mp
  rw [card_sdiff h.1, h.2]
  omega

omit [Fintype V] in
private theorem cover_insert_eq {X Y : State G} (h : maskCover G X Y)
    {i : V} (hi : i ∈ Y.val \ X.val) : insert i X.val = Y.val := by
  have hsub : insert i X.val ⊆ Y.val := insert_subset (mem_sdiff.mp hi).1 h.1
  apply eq_of_subset_of_card_le hsub
  rw [card_insert_of_not_mem (mem_sdiff.mp hi).2, h.2]

omit [Fintype V] in
theorem maskCover_eq_insert {X Y : State G} (h : maskCover G X Y) :
    ∃ i : V, ∃ hi : Available G X i, Y = insertState G X i hi := by
  obtain ⟨i, hi⟩ := nonempty_cover_sdiff G h
  have he := cover_insert_eq G h hi
  have ha : Available G X i := ⟨(mem_sdiff.mp hi).2, by rw [he]; exact Y.property⟩
  exact ⟨i, ha, Subtype.ext he.symm⟩

/-- The number of ways to reveal one additional occupied vertex inside a
fixed completion is exactly the number of unreported occupied vertices. -/
theorem maskCover_outCount {X U : State G} (h : X.val ⊆ U.val) :
    (univ.filter fun Y : State G => maskCover G X Y ∧ Y.val ⊆ U.val).card =
      U.val.card - X.val.card := by
  rw [← card_sdiff h]
  symm
  have hAvail (i : V) (hi : i ∈ U.val \ X.val) : Available G X i := by
    refine ⟨(mem_sdiff.mp hi).2, U.property.mono ?_⟩
    exact insert_subset (mem_sdiff.mp hi).1 h
  refine card_bij (fun i hi => insertState G X i (hAvail i hi)) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, maskCover_insert G X i (hAvail i hi),
      insert_subset (mem_sdiff.mp hi).1 h⟩
  · intro i hi j hj he
    have hvals := congrArg Subtype.val he
    change insert i X.val = insert j X.val at hvals
    have hmem : i ∈ insert j X.val := hvals ▸ mem_insert_self _ _
    exact (mem_insert.mp hmem).resolve_right (mem_sdiff.mp hi).2
  · intro Y hY
    obtain ⟨_, hXY, hYU⟩ := mem_filter.mp hY
    obtain ⟨i, hi⟩ := nonempty_cover_sdiff G hXY
    have hiU : i ∈ U.val \ X.val := mem_sdiff.mpr ⟨hYU (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
    exact ⟨i, hiU, Subtype.ext (cover_insert_eq G hXY hi)⟩

/-- The number of possible last occupied sites revealed into a fixed mask. -/
theorem maskCover_inCount (Y : State G) :
    (univ.filter fun X : State G => maskCover G X Y).card = Y.val.card := by
  symm
  refine card_bij (fun i _ => eraseState G Y i) ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, erase_subset _ _, ?_⟩
    change Y.val.card = (Y.val.erase i).card + 1
    have hpos := card_pos.mpr ⟨i, hi⟩
    rw [card_erase_of_mem hi]
    omega
  · intro i hi j hj hEq
    by_contra hij
    have hv := congrArg Subtype.val hEq
    change Y.val.erase i = Y.val.erase j at hv
    have hmem : i ∈ Y.val.erase j := mem_erase.mpr ⟨hij, hi⟩
    rw [← hv] at hmem
    exact (mem_erase.mp hmem).1 rfl
  · intro X hX
    have hc := (mem_filter.mp hX).2
    obtain ⟨i, hi⟩ := nonempty_cover_sdiff G hc
    refine ⟨i, (mem_sdiff.mp hi).1, Subtype.ext ?_⟩
    change Y.val.erase i = X.val
    rw [← cover_insert_eq G hc hi, erase_insert (mem_sdiff.mp hi).2]

/-- Unnormalized mass of a posterior mask after fugacity attenuation. The
input weight can be a probability mass or a signed mass carrying an observable. -/
def maskWeight (b : State G → ℝ) (X : State G) (t : ℝ) : ℝ :=
  ∑ Y, if X.val ⊆ Y.val then b Y * Real.exp (-((Y.val.card - X.val.card : ℕ) : ℝ) * t) else 0

def maskOccupied (i : V) (Y : State G) : ℝ := if i ∈ Y.val then 1 else 0

theorem maskWeight_occupied (b : State G → ℝ) (X : State G) (i : V)
    (hi : Available G X i) (t : ℝ) :
    maskWeight G (fun Y => b Y * maskOccupied G i Y) X t =
      Real.exp (-t) * maskWeight G b (insertState G X i hi) t := by
  let Z := insertState G X i hi
  have hZ : Z.val = insert i X.val := rfl
  unfold maskWeight
  rw [mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  change (if X.val ⊆ Y.val then b Y * maskOccupied G i Y *
      Real.exp (-((Y.val.card - X.val.card : ℕ) : ℝ) * t) else 0) =
    Real.exp (-t) * (if Z.val ⊆ Y.val then b Y *
      Real.exp (-((Y.val.card - Z.val.card : ℕ) : ℝ) * t) else 0)
  by_cases hXY : X.val ⊆ Y.val <;> by_cases hiY : i ∈ Y.val
  · have hZY : Z.val ⊆ Y.val := hZ.symm ▸ insert_subset hiY hXY
    have hc := card_le_card hZY
    have hZc : Z.val.card = X.val.card + 1 := (maskCover_insert G X i hi).2
    have he : Y.val.card - Z.val.card + 1 = Y.val.card - X.val.card := by omega
    have he' := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast at he'
    simp only [maskOccupied, if_pos hiY, if_pos hXY, if_pos hZY, mul_one]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    nlinarith only [congrArg (fun r : ℝ => r * t) he']
  · have hZY : ¬ Z.val ⊆ Y.val := fun H => hiY (H (hZ.symm ▸ mem_insert_self _ _))
    simp [maskOccupied, hXY, hiY, hZY]
  · have hZY : ¬ Z.val ⊆ Y.val := fun H => hXY ((hZ.symm ▸ subset_insert i X.val).trans H)
    simp [hXY, hZY]
  · have hZY : ¬ Z.val ⊆ Y.val := fun H => hXY ((hZ.symm ▸ subset_insert i X.val).trans H)
    simp [hXY, hZY]

theorem maskWeight_pos (b : State G → ℝ) (hb : ∀ X, 0 < b X) (X : State G) (t : ℝ) :
    0 < maskWeight G b X t := by
  unfold maskWeight
  refine (hb X).trans_le ?_
  have hsum := single_le_sum (f := fun Y : State G => if X.val ⊆ Y.val then
    b Y * Real.exp (-((Y.val.card - X.val.card : ℕ) : ℝ) * t) else 0)
    (fun Y _ => by
      dsimp only
      split
      · exact mul_nonneg (hb Y).le (Real.exp_pos _).le
      · exact le_rfl) (mem_univ X)
  simpa only [Subset.rfl, if_pos, Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul,
    Real.exp_zero, mul_one] using hsum

theorem maskWeight_hasDerivAt (b : State G → ℝ) (X : State G) (t : ℝ) :
    HasDerivAt (maskWeight G b X)
      (-Real.exp (-t) * ∑ Y, maskEdge G X Y * maskWeight G b Y t) t := by
  let F (U : State G) (s : ℝ) :=
    if X.val ⊆ U.val then b U * Real.exp (-((U.val.card - X.val.card : ℕ) : ℝ) * s) else 0
  let d (U : State G) := U.val.card - X.val.card
  have hterm (U : State G) : HasDerivAt (F U)
      (if X.val ⊆ U.val then -(d U : ℝ) * F U t else 0) t := by
    by_cases h : X.val ⊆ U.val
    · have h_exp := ((hasDerivAt_id t).const_mul (-(d U : ℝ))).exp.const_mul (b U)
      simp only [F, if_pos h]
      convert h_exp using 1
      dsimp [id, d]
      ring
    · simpa only [F, if_neg h] using (hasDerivAt_const t (0 : ℝ))
  have hsum : HasDerivAt (maskWeight G b X)
      (∑ U, if X.val ⊆ U.val then -(d U : ℝ) * F U t else 0) t :=
    HasDerivAt.sum fun U _ => hterm U
  convert hsum using 1
  unfold maskWeight
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  have he (Y : State G) : -Real.exp (-t) * (maskEdge G X Y *
      (if Y.val ⊆ U.val then
        b U * Real.exp (-((U.val.card - Y.val.card : ℕ) : ℝ) * t) else 0)) =
      if maskCover G X Y ∧ Y.val ⊆ U.val then
        -(b U * Real.exp (-(d U : ℝ) * t)) else 0 := by
    by_cases hXY : maskCover G X Y <;> by_cases hYU : Y.val ⊆ U.val
    · have hcard := card_le_card hYU
      have hcard' := hXY.2
      have hdiff : (U.val.card - Y.val.card : ℕ) + 1 = d U := by unfold d; omega
      have hdiff' := congrArg (fun n : ℕ => (n : ℝ)) hdiff
      push_cast at hdiff'
      simp only [maskEdge, hXY, hYU, and_self, if_true, one_mul, neg_mul]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      nlinarith only [congrArg (fun r : ℝ => r * t) hdiff']
    · simp [maskEdge, hXY, hYU]
    · simp [maskEdge, hXY]
    · simp [maskEdge, hXY]
  simp only [he, ← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hXU : X.val ⊆ U.val
  · rw [maskCover_outCount G hXU, if_pos hXU]
    simp only [F, if_pos hXU, d]
    ring
  · have hfilter : (univ.filter fun Y : State G => maskCover G X Y ∧ Y.val ⊆ U.val) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun Y _ h => hXU (h.1.1.trans h.2)
    simp [hfilter, hXU]

def maskReveal (X : State G) (t : ℝ) : ℝ := (1 - Real.exp (-t)) ^ X.val.card

theorem maskReveal_hasDerivAt (X : State G) (t : ℝ) :
    HasDerivAt (maskReveal G X)
      (Real.exp (-t) * ∑ Y, maskEdge G Y X * maskReveal G Y t) t := by
  have h_exp := (hasDerivAt_id t).neg.exp
  have h_pow := (h_exp.const_sub (1 : ℝ)).pow X.val.card
  unfold maskReveal
  convert h_pow using 1
  simp only [id_eq, neg_mul, mul_one, neg_neg]
  have he (Y : State G) : maskEdge G Y X * (1 - Real.exp (-t)) ^ Y.val.card =
      if maskCover G Y X then (1 - Real.exp (-t)) ^ (X.val.card - 1) else 0 := by
    by_cases h : maskCover G Y X
    · simp only [maskEdge, h, if_true, one_mul]
      congr 1
      have := h.2
      omega
    · simp [maskEdge, h]
  simp only [he, ← sum_filter, sum_const, nsmul_eq_mul, maskCover_inCount]
  ring

end

end Transition.TreeField

#print axioms Transition.TreeField.maskCover_outCount
#print axioms Transition.TreeField.maskCover_inCount
#print axioms Transition.TreeField.maskWeight_occupied
#print axioms Transition.TreeField.maskWeight_hasDerivAt
#print axioms Transition.TreeField.maskReveal_hasDerivAt
