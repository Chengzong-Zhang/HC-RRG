import Transition.TablePieceDB
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}


variable [Countable V] [IsProbabilityMeasure ν] {F : Record V → ℝ}

abbrev panel (T : SimpleGraph V) (A : Finset V) := T.comap (fun i : ↑A => i.val)

def localMean (T : SimpleGraph V) (l : ℝ) (J A : Finset V) (F : Record V → ℝ) (x : Record V) :=
  mean (hardCore (panel T A) (fun _ => l)) (fun X => F (chart J X x))

theorem frame_le (hr : Reversible N ν l) (hN : TreePorts T N)
    (hA : A ⊆ J) (hf : Measurable F) (hb : ∀ᵐ x ∂ν, |F x| ≤ B)
    (h : ∀ᵐ x ∂ν, x ∈ frame N J A → localMean T l J A F x ≤ 0) :
    (∫ x in frame N J A, F x ∂ν) ≤ 0 := by
  have hi : Integrable F ν := (integrable_const B).mono' hf.aestronglyMeasurable
    (hb.mono fun _ h' => by simpa using h')
  have hm (X : Slice T A) : Integrable (fun x => l ^ X.val.card * F (chart J X x)) ν := by
    apply Integrable.const_mul
    refine (integrable_const B).mono' (hf.comp (put_measurable J (points X))).aestronglyMeasurable ?_
    filter_upwards [finite_toggles hr.db hr.positive hr.consistent hb] with x hx
    obtain ⟨L,_,he⟩ := put_moves ((points_sub X).trans hA) x
    rw [Real.norm_eq_abs,chart,he.symm]
    exact hx L
  have hh : (frame N J A).indicator F =ᵐ[ν]
      (fun x => ∑ X : Slice T A, (piece N J X).indicator F x) := by
    filter_upwards [hr.perfect] with x hx
    by_cases ha : x ∈ frame N J A
    · obtain ⟨X,hX⟩ := hx.select_piece hN ha
      rw [Set.indicator_of_mem ha,sum_eq_single_of_mem X (mem_univ _)
        (fun _ _ h' => Set.indicator_of_not_mem (fun hY => h' (piece_unique hY hX)) F),
        Set.indicator_of_mem hX]
    rw [Set.indicator_of_not_mem ha]
    exact (sum_eq_zero fun _ _ => Set.indicator_of_not_mem (fun hY => ha hY.1) F).symm
  rw [← integral_indicator (frame_measurable _ _ _),integral_congr_ae hh,
    integral_finset_sum _ fun X _ => hi.indicator (piece_measurable _ _ X)]
  simp_rw [integral_indicator (piece_measurable _ _ _),piece_integral hr hN hA _ F hf,
    ← integral_const_mul]
  rw [← integral_finset_sum _ fun X _ => (hm X).integrableOn]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (piece_measurable N J (baseState T A))]
    with x hx hp
  have ho := hx hp.1
  simp only [localMean,mean,hardCore,weight,prod_const,div_mul_eq_mul_div,
    ← sum_div] at ho
  rw [div_le_iff₀ (partition_pos _ _ (fun _ => hr.positive.le)),zero_mul] at ho
  exact ho

theorem pooled_le (hr : Reversible N ν l) (hN : TreePorts T N)
    (hf : Measurable F) (hb : ∀ᵐ x ∂ν, |F x| ≤ B)
    (h : ∀ A ⊆ J, ∀ᵐ x ∂ν, x ∈ frame N J A → localMean T l J A F x ≤ 0) :
    (∫ x, F x ∂ν) ≤ 0 := by
  have hi : Integrable F ν := (integrable_const B).mono' hf.aestronglyMeasurable
    (hb.mono fun _ h' => by simpa using h')
  have he : F = fun x => ∑ A ∈ J.powerset, (frame N J A).indicator F x := by
    funext x
    have ha : active N J x ∈ J.powerset := mem_powerset.mpr (filter_subset _ _)
    rw [sum_eq_single_of_mem _ ha (fun A _ hA =>
      Set.indicator_of_not_mem (show x ∉ frame N J A from fun he => hA (show active N J x = A from he).symm) F),
      Set.indicator_of_mem (show x ∈ frame N J (active N J x) from rfl)]
  conv_lhs => rw [he]
  rw [integral_finset_sum _ fun _ _ => hi.indicator (frame_measurable _ _ _)]
  apply sum_nonpos
  intro A ha
  rw [integral_indicator (frame_measurable _ _ _)]
  exact frame_le hr hN (mem_powerset.mp ha) hf hb (h A (mem_powerset.mp ha))
end
end Transition.Table

#print axioms Transition.Table.pooled_le
