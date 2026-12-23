import Transition.TableMoves
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}

def clearList : List V → Record V → Record V
  | [], x => x
  | i :: L, x => clearList L (if x.1 i [] then shift i x else x)

def clear (J : Finset V) := clearList J.toList

theorem clear_measurable [Countable V] (J : Finset V) : Measurable (clear J) := by
  unfold clear
  generalize J.toList = L
  induction L with
  | nil => exact measurable_id
  | cons i L ih =>
    exact ih.comp (Measurable.ite (occupied_measurable i) (shift_continuous i).measurable measurable_id)

theorem clear_moves (J : Finset V) (x : Record V) : Moves (↑J) x (clear J x) := by
  suffices ∀ L : List V, (∀ i ∈ L, i ∈ J) → Moves (↑J) x (clearList L x) from
    this _ (fun i hi => mem_toList.mp hi)
  intro L
  induction L generalizing x with
  | nil => exact fun _ => Moves.refl _ _
  | cons i L ih =>
    intro hL
    rw [clearList]
    refine Moves.trans ?_ (ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj)))
    split
    · exact Moves.step (hL _ List.mem_cons_self) _
    exact Moves.refl _ _

theorem Perfect.cleared (hx : Perfect N x) (hi : i ∈ J) : (clear J x).1 i [] = false := by
  suffices ∀ L : List V, (i ∈ L ∨ x.1 i [] = false) → (clearList L x).1 i [] = false from
    this _ (Or.inl (mem_toList.mpr hi))
  intro L
  induction L generalizing x with
  | nil => simp [clearList]
  | cons j L ih =>
    intro h
    rw [clearList]
    split
    next hj =>
      apply ih (hx.step _)
      by_cases he : j = i
      · subst j
        exact Or.inr (Bool.eq_false_iff.mpr fun he =>
          Bool.false_ne_true (((hx.flips i).mp he).1.symm.trans hj))
      rw [show (shift j x).1 i [] = x.1 i [] from hx.valid.fixed [] _ _ he]
      simpa [Ne.symm he] using h
    next hj =>
      apply ih hx
      by_cases he : j = i
      · exact Or.inr (he ▸ Bool.eq_false_iff.mpr hj)
      simpa [Ne.symm he] using h

theorem Perfect.clear_same (hx : Perfect N x) (h : Moves (↑J) x z) :
    clear J z = clear J x :=
  hx.unique (h.trans (clear_moves J z)) (clear_moves J x) fun _ hi =>
    ((hx.moves h).cleared hi).trans (hx.cleared hi).symm

def Prescribed (N : V → Fin d → V) (J A : Finset V) (z : Record V) :=
  A ⊆ J ∧ ∀ i ∈ A, ∀ j, N i j ∉ A ∧ (N i j ∉ J → z.1 (N i j) [] = false)

theorem Perfect.fill (hx : Perfect N x) (h : Prescribed N J A x) (L : List V)
    (hL : ∀ u ∈ L, u ∈ A) (hn : L.Nodup) :
    ∀ i ∈ J, (after L (clear J x)).1 i [] = true ↔ i ∈ L := by
  induction L using List.reverseRecOn with
  | nil =>
    intro i hi
    simp [after,hx.cleared hi]
  | append_singleton L u ih =>
    obtain ⟨hn',hu⟩ := List.nodup_append_comm.mp hn |> List.nodup_cons.mp
    have ha := hL u (by simp)
    have hL' : ∀ j ∈ L, j ∈ A := fun j hj => hL j (by simp [hj])
    let z := after L (clear J x)
    have hz : Moves (↑J) x z :=
      (clear_moves J x).trans ⟨L,fun j hj => h.1 (hL' j hj),rfl⟩
    have h₁ (i) (hi : i ∈ J) : z.1 i [] = true ↔ i ∈ L := ih hL' hu i hi
    have h₂ : Table.legal N u z := by
      refine ⟨Bool.eq_false_iff.mpr fun h' => hn' ((h₁ u (h.1 ha)).mp h'),fun j => ?_⟩
      by_cases hj : N u j ∈ J
      · exact Bool.eq_false_iff.mpr fun h' =>
          (h.2 u ha j).1 (hL' _ ((h₁ _ hj).mp h'))
      exact (hx.fixed hz hj).trans ((h.2 u ha j).2 hj)
    intro i hi
    rw [← after_append]
    change (shift u z).1 i [] = true ↔ _
    by_cases he : u = i
    · subst i
      exact iff_of_true (((hx.moves hz).flips _).mpr h₂) (by simp)
    rw [show (shift u z).1 i [] = z.1 i [] from (hx.moves hz).valid.fixed [] _ _ he,h₁ i hi]
    simp [Ne.symm he]

end
end Transition.Table

#print axioms Transition.Table.Perfect.fill
