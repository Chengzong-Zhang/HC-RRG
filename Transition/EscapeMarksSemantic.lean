import Transition.EscapeMarksRoot
import Transition.EscapeMarksSpec

namespace Transition.EscapeMarks
open Classical Finset Filter P8Hardcore
noncomputable section

private theorem native_of_core {d n : ℕ} {s : ℝ} {G : Graph n}
    (hb : BirthConclusion d n G) (hr : RestConclusion d s n G) :
    EscapeMarksNative d s G := by
  intro S hS hsize
  refine ⟨hr ⟨S,hS⟩ hsize,?_⟩
  intro B hB hd hsmall z hz hz'
  have ht := hb S B hS hB hd hsmall z hz.le hz'
  have hv : candidates G S true B =
      univ.filter (fun v => v ∉ S ∧ v ∉ B ∧ ∀ u ∈ B, ¬G.Adj v u) := by
    ext v
    simp only [candidates,mem_filter,mem_univ,true_and]
    simp only [SimpleGraph.adj_comm G v, and_left_comm, true_implies]
  simpa only [BirthInequality,counts,profile,weightedExcess,classSet,K,L,N,hv,neg_div] using ht

theorem escape_marks_semantic_proved : EscapeMarksSemantic := by
  apply eventually_atTop.mp
  filter_upwards [escape_marks_proved] with d hd
  intro s hs hscale ε hε
  obtain ⟨m,hm⟩ := hd s ⟨hs,hscale⟩ (min ε (1/2)) (by positivity)
  refine ⟨m,fun n hn heven hdn => ?_⟩
  have hp := hm n hn heven hdn
  unfold uniformProb at hp
  constructor
  · change 0 < Fintype.card (RegularGraph d n)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
    linarith [min_le_right ε (1/2)]
  · refine ((sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine card_le_card (fun G hG => ?_)
    simp only [mem_filter] at hG ⊢
    exact ⟨mem_univ _,native_of_core hG.2.1 hG.2.2⟩

end
end Transition.EscapeMarks

#print axioms Transition.EscapeMarks.escape_marks_semantic_proved
