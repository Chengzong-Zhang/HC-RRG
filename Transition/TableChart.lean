import Transition.TableFrame
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}


variable {X : Slice T A} {u : ↑A}

theorem Perfect.piece_free (hx : Perfect N x) (hN : TreePorts T N)
    (hp : x ∈ piece N J X)
    (hu : Available _ X u) : x ∈ freeSet N u.val := by
  obtain ⟨h₁,h₂⟩ := (available_iff_neighbors _ X u).mp hu
  refine ⟨Bool.eq_false_iff.mpr (fun h => h₁ ((hp.2 _).mp h)),fun j => ?_⟩
  by_cases hj : N u j ∈ J
  · apply Bool.eq_false_iff.mpr
    intro he
    let k : ↑A := ⟨N u j,hx.active_true hN hp.1 hj he⟩
    exact h₂ k ((hp.2 k).mp he) (hN.adj _ _)
  have h₃ : u.val ∈ active N J x := (congrArg (fun Z : Finset V => u.val ∈ Z)
    (show active N J x = A from hp.1)).mpr u.property
  exact (mem_filter.mp h₃).2 j hj

theorem Perfect.piece_toggle (hx : Perfect N x) (hN : TreePorts T N)
    (hA : A ⊆ J) (hu : Available _ X u) :
    x ∈ piece N J X ↔ x ∈ freeSet N u.val ∧ shift u.val x ∈ piece N J (insertState _ X u hu) := by
  have hm : Moves (↑J) x (shift u.val x) := Moves.step (hA u.property) _
  have he (i : ↑A) (hi : i ≠ u) : (shift u.val x).1 i [] = x.1 i [] :=
    hx.valid.fixed [] _ _ (fun e => hi (Subtype.ext e.symm))
  have hi (i : ↑A) : i ∈ (insertState _ X u hu).val ↔ i = u ∨ i ∈ X.val := @mem_insert _ (fun a b => propDecidable (a = b)) _ _ _
  constructor
  · intro hp
    have hf := hx.piece_free hN hp hu
    refine ⟨hf,(hx.frame_moves hm).mpr hp.1,fun i => ?_⟩
    rw [hi]
    by_cases e : i = u
    · subst i
      exact iff_of_true ((hx.flips u).mpr hf) (Or.inl rfl)
    rw [he i e,or_iff_right e]
    exact hp.2 _
  rintro ⟨hf,ha,hb⟩
  refine ⟨(hx.frame_moves hm).mp ha,fun i => ?_⟩
  by_cases e : i = u
  · subst i
    exact iff_of_false (Bool.eq_false_iff.mp hf.1) hu.1
  rw [← he i e,hb,hi,or_iff_right e]

theorem Perfect.unambiguous (hx : Perfect N x) (hN : TreePorts T N)
    (hz : Moves (↑J) x z) (hw : Moves (↑J) x w)
    (hp : z ∈ piece N J X) (hq : w ∈ piece N J X) : z = w := by
  apply hx.unique hz hw
  intro i hi
  apply Bool.eq_iff_iff.mpr
  by_cases ha : i ∈ A
  · exact (hp.2 ⟨i,ha⟩).trans (hq.2 ⟨i,ha⟩).symm
  exact iff_of_false (fun h => ha ((hx.moves hz).active_true hN hp.1 hi h))
    (fun h => ha ((hx.moves hw).active_true hN hq.1 hi h))

theorem Perfect.chart_insert (hx : Perfect N x) (hN : TreePorts T N)
    (ha : x ∈ frame N J A) (hA : A ⊆ J) (hu : Available _ X u) :
    chart J (insertState _ X u hu) x = shift u.val (chart J X x) := by
  have hm := put_moves ((points_sub X).trans hA) x
  exact hx.unambiguous hN (put_moves ((points_sub _).trans hA) x)
    (hm.trans (Moves.step (hA u.property) _)) (hx.chart_piece hN ha hA _)
    (((hx.moves hm).piece_toggle hN hA hu).mp (hx.chart_piece hN ha hA X)).2

end
end Transition.Table

#print axioms Transition.Table.Perfect.chart_insert
