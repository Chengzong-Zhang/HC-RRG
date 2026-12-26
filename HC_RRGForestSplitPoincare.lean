import HC_RRGForestSplitDeathForm

namespace Transition.Green
open Classical Finset P8Hardcore Local
open scoped Compat
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B C : Finset V}

/-- Component Poincaré bounds tensorize with the same constant. -/
theorem forest_split_poincare (s : Split G B C) (u : V → ℝ) (hu : ∀ i, 0 < u i)
    {A : ℝ} (hA : 0 ≤ A)
    (hB : ∀ g : State (blockGraph G B) → ℝ,
      variance (hardCore (blockGraph G B) (u ∘ Subtype.val)) g ≤
        A * birthEnergy (blockGraph G B) (u ∘ Subtype.val) g)
    (hC : ∀ g : State (blockGraph G C) → ℝ,
      variance (hardCore (blockGraph G C) (u ∘ Subtype.val)) g ≤
        A * birthEnergy (blockGraph G C) (u ∘ Subtype.val) g)
    (f : State G → ℝ) : variance (hardCore G u) f ≤ A * birthEnergy G u f := by
  let p := hardCore (blockGraph G B) (u ∘ Subtype.val)
  let q := hardCore (blockGraph G C) (u ∘ Subtype.val)
  have hp := hc_prob (blockGraph G B) (u ∘ Subtype.val) (fun i => (hu i.val).le)
  have hq := hc_prob (blockGraph G C) (u ∘ Subtype.val) (fun i => (hu i.val).le)
  let DB (X : State (blockGraph G B)) (Y : State (blockGraph G C)) :=
    ∑ i : ↥B, deathAt G f i.val (glue s X Y)
  let DC (X : State (blockGraph G B)) (Y : State (blockGraph G C)) :=
    ∑ i : ↥C, deathAt G f i.val (glue s X Y)
  have hbirthB : birthEnergy (blockGraph G B) (u ∘ Subtype.val) (avgC u s f) ≤
      mean p (fun X => mean q (DB X)) := by
    rw [← death_eq (blockGraph G B) (u ∘ Subtype.val) (fun i => hu i.val)]
    unfold mean
    rw [sum_comm]
    refine sum_le_sum fun X _ => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hp.1 X)
    change (∑ i, deathAt (blockGraph G B) (avgC u s f) i X) ≤ mean q (DB X)
    unfold DB mean
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun i _ => forest_avgC_death_le s u (fun i => (hu i).le) f X i
  have hbirthC (X : State (blockGraph G B)) :
      birthEnergy (blockGraph G C) (u ∘ Subtype.val) (fun Y => f (glue s X Y)) =
        mean q (DC X) := by
    rw [← death_eq (blockGraph G C) (u ∘ Subtype.val) (fun i => hu i.val)]
    unfold mean DC
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    refine sum_congr rfl fun i _ => ?_
    congr 1
    unfold deathAt
    dsimp only
    simp only [glue_swap s X]
    rw [forest_glue_erase s.swap Y X i]
  rw [forest_split_variance s u (fun i => (hu i).le) f]
  calc
    _ ≤ A * birthEnergy (blockGraph G B) (u ∘ Subtype.val) (avgC u s f) +
        mean p (fun X => A * birthEnergy (blockGraph G C) (u ∘ Subtype.val)
          (fun Y => f (glue s X Y))) := by
      exact add_le_add (hB _) (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hC _) (hp.1 X))
    _ ≤ A * mean p (fun X => mean q (DB X)) + A * mean p (fun X => mean q (DC X)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hbirthB hA)
      apply le_of_eq
      simp only [hbirthC, mean, mul_sum]
      refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
      ring
    _ = A * birthEnergy G u f := by
      rw [forest_split_death_form s u hu f]
      unfold mean
      simp only [DB, DC, mul_add, sum_add_distrib]
      ring

end
end Transition.Green


