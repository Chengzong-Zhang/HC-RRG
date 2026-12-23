import Transition.TableInvariantLabels
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V}

def Perfect (N : V → Fin d → V) (x : Record V) :=
  ∀ L, Consistent N (after L x)

def Moves (D : Set V) (x z : Record V) :=
  ∃ L, (∀ i ∈ L, i ∈ D) ∧ after L x = z

theorem after_append (L M : List V) (x : Record V) :
    after M (after L x) = after (L ++ M) x := by simp [after,List.append_assoc]

theorem Perfect.valid (hx : Perfect N x) : Consistent N x := hx []

theorem Moves.refl (D : Set V) (x : Record V) : Moves D x x :=
  ⟨[],by simp,rfl⟩

theorem Moves.step (hi : i ∈ D) (x : Record V) : Moves D x (shift i x) :=
  ⟨[i],by simpa using hi,rfl⟩

theorem Moves.trans (h : Moves D x z) (h' : Moves D z w) : Moves D x w := by
  obtain ⟨L,hL,rfl⟩ := h
  obtain ⟨M,hM,rfl⟩ := h'
  exact ⟨L++M,fun i hi => (List.mem_append.mp hi).elim (hL i) (hM i),(after_append _ _ _).symm⟩

theorem Moves.mono {E : Set V} (h : Moves D x z) (he : D ⊆ E) : Moves E x z := by
  obtain ⟨L,hL,rfl⟩ := h
  exact ⟨L,fun i hi => he (hL i hi),rfl⟩

theorem Perfect.moves (hx : Perfect N x) (h : Moves D x z) : Perfect N z := by
  obtain ⟨L,_,rfl⟩ := h
  intro M
  rw [after_append]
  exact hx _

theorem Perfect.step (hx : Perfect N x) (i : V) : Perfect N (shift i x) :=
  hx.moves (Moves.step (Set.mem_univ _) _)

theorem Perfect.unique (hx : Perfect N x) (h : Moves D x z) (h' : Moves D x w)
    (he : ∀ i ∈ D, z.1 i [] = w.1 i []) : z = w := by
  obtain ⟨L,hL,rfl⟩ := h
  obtain ⟨M,hM,rfl⟩ := h'
  apply hx.valid.lists
  intro i hi
  have h₁ := he i ((List.mem_append.mp hi).elim (hL i) (hM i))
  simpa only [after,List.append_nil] using h₁

theorem Perfect.fixed (hx : Perfect N x) (h : Moves D x z) (hi : i ∉ D) :
    z.1 i [] = x.1 i [] := by
  obtain ⟨L,hL,rfl⟩ := h
  induction L generalizing x with
  | nil => rfl
  | cons u L ih =>
    exact (ih (hx.step u) (fun j hj => hL j (List.mem_cons_of_mem _ hj))).trans
      (hx.valid.fixed [] u i (fun he => hi (he ▸ hL u List.mem_cons_self)))

theorem Perfect.flips (hx : Perfect N x) (i : V) :
    (shift i x).1 i [] = true ↔ Table.legal N i x := by
  rw [← flag_eq,← free_eq]
  exact iff_of_eq (congrArg (· = (1:ℝ)) (hx.valid.spin [] i))

theorem Perfect.noConflict (hx : Perfect N x) (hi : x.1 i [] = true) (j : Fin d) (e : i ≠ N i j) :
    x.1 (N i j) [] = false := by
  have h := (hx.step i).flips i
  rw [show shift i (shift i x) = x from hx.valid.involution [] i] at h
  have h₁ := h.mp hi
  exact (hx.valid.fixed [] i _ e).symm.trans (h₁.2 j)

end
end Transition.Table

#print axioms Transition.Table.Perfect.unique
