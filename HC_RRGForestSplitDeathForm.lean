import HC_RRGForestSplitJensen

namespace Transition.Green
open Classical Finset P8Hardcore Local
open scoped Compat
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B C : Finset V}

/-- The complete death form decomposes into the two component death forms. -/
theorem forest_split_death_form (s : Split G B C) (u : V → ℝ)
    (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    birthEnergy G u f =
      mean (hardCore (blockGraph G B) (u ∘ Subtype.val)) (fun X =>
        mean (hardCore (blockGraph G C) (u ∘ Subtype.val)) (fun Y =>
          (∑ i : ↥B, deathAt G f i.val (glue s X Y)) +
          (∑ i : ↥C, deathAt G f i.val (glue s X Y)))) := by
  rw [← death_eq G u hu f]
  have he : (∑ i, mean (hardCore G u) (deathAt G f i)) =
      mean (hardCore G u) (fun Z => ∑ i, deathAt G f i Z) := by
    unfold mean
    simp only [mul_sum]
    rw [sum_comm]
  rw [he, split_mean_product s u]
  congr 1
  funext X
  congr 1
  funext Y
  exact split_sum s (fun i => deathAt G f i (glue s X Y))

end
end Transition.Green
