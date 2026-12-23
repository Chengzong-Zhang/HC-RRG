import Transition.TableChart
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}


variable [Countable V] {X : Slice T A} {u : ↑A}
theorem Reversible.perfect (h : Reversible N ν l) : ∀ᵐ x ∂ν, Perfect N x :=
  finite_toggles h.db h.positive h.consistent h.consistent

theorem piece_balance (hr : Reversible N ν l) (hN : TreePorts T N)
    (hA : A ⊆ J) (hu : Available _ X u) :
    ν.restrict (piece N J (insertState _ X u hu)) =
      ENNReal.ofReal l • (ν.restrict (piece N J X)).map (shift u.val) := by
  letI : DecidableEq ↑A := fun a b => propDecidable (a = b)
  let Y := insertState _ X u hu
  have hp := piece_measurable N J Y
  have hs : piece N J Y ⊆ occupiedSet u.val :=
    fun _ h => (h.2 u).mpr (mem_insert_self _ _)
  let S : Set (Record V) := (shift u.val ⁻¹' piece N J Y) ∩ freeSet N u.val
  have he : S =ᵐ[ν] piece N J X := by
    filter_upwards [hr.perfect] with x hx
    exact propext (and_comm.trans (hx.piece_toggle hN hA hu).symm)
  have h := hr.db u.val
  unfold MeasureDB at h
  change ν.restrict (piece N J Y) = _
  conv_lhs =>
    rw [← Set.inter_eq_self_of_subset_left hs,← Measure.restrict_restrict hp,h,Measure.restrict_smul,
      Measure.restrict_map (shift_continuous _).measurable hp,
      Measure.restrict_restrict (hp.preimage (shift_continuous _).measurable),Measure.restrict_congr_set he]

abbrev baseState (T : SimpleGraph V) (A : Finset V) : Slice T A := emptyState _

theorem piece_integral (hr : Reversible N ν l) (hN : TreePorts T N)
    (hA : A ⊆ J) (X : Slice T A) (F : Record V → ℝ) (hf : Measurable F) :
    (∫ x in piece N J X, F x ∂ν) =
    l^X.val.card * ∫ x in piece N J (baseState T A), F (chart J X x) ∂ν := by
  letI : DecidableEq ↑A := fun a b => propDecidable (a = b)
  induction hk : X.val.card using Nat.strong_induction_on generalizing X F with
  | h k ih =>
    by_cases hem : X.val = ∅
    · have hx : X = baseState T A := Subtype.ext hem
      subst X
      rw [← hk]
      simp only [baseState,emptyState,card_empty,pow_zero,one_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hr.perfect,ae_restrict_mem (piece_measurable N J (baseState T A))]
        with x hx hp
      exact congrArg F (hx.unambiguous hN (Moves.refl _ _)
        (put_moves ((points_sub _).trans hA) x) hp (hx.chart_piece hN hp.1 hA _))
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hem
    let Y := eraseState _ X i
    have hu : Available _ Y i := by
      refine ⟨by simp [Y,eraseState],?_⟩
      have eh : insert i Y.val = X.val := insert_erase hi
      rw [eh]
      exact X.property
    have hid : insertState _ Y i hu = X := Subtype.ext (insert_erase hi)
    have hc : Y.val.card + 1 = k := (card_erase_add_one hi).trans hk
    have he := piece_balance hr hN hA hu
    rw [hid] at he
    rw [he,integral_smul_measure,integral_map (shift_continuous _).measurable.aemeasurable
      hf.aestronglyMeasurable,ENNReal.toReal_ofReal hr.positive.le,smul_eq_mul]
    rw [ih _ (Nat.lt_of_succ_le hc.le) Y (fun x => F (shift i.val x)) (hf.comp (shift_continuous _).measurable) rfl,
      ← mul_assoc,← hc,pow_succ']
    apply congrArg (fun s : ℝ => (l * l ^ Y.val.card)*s)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hr.perfect,ae_restrict_mem (piece_measurable N J (baseState T A))]
      with x hx hp
    have h := hx.chart_insert hN hp.1 hA hu
    rw [hid] at h
    rw [h]

end
end Transition.Table

#print axioms Transition.Table.piece_integral
