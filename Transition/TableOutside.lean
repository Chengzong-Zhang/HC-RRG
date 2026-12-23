import Transition.TablePut
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}

variable {f : Record V → ℝ}

def OutsideFixed (D : Set V) (S : Finset V) (f : Record V → ℝ) (x : Record V) :=
  ∀ i ∈ D, i ∉ S → f (shift i x) = f x

def AllFixed (D : Set V) (S : Finset V) (f : Record V → ℝ) (x : Record V) :=
  ∀ L, OutsideFixed D S f (after L x)

theorem AllFixed.moves (h : AllFixed D S f x) (hm : Moves D x z) : AllFixed D S f z := by
  obtain ⟨L,_,rfl⟩ := hm
  intro M
  rw [after_append]
  exact h _

theorem AllFixed.constant (h : AllFixed D S f x) (hm : Moves (D \ (↑S : Set V)) x z) :
    f z = f x := by
  obtain ⟨L,hL,rfl⟩ := hm
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    have hi := hL i List.mem_cons_self
    exact (ih (h.moves (Moves.step hi.1 _)) (fun _ hj => hL _ (List.mem_cons_of_mem _ hj))).trans
      (h [] i hi.1 hi.2)

theorem AllFixed.agree (h : AllFixed D S f x) (hx : Perfect N x) (hJ : (↑J : Set V) ⊆ D)
    (hz : Moves (↑J) x z) (hw : Moves (↑J) x w) (he : ∀ i ∈ S, z.1 i [] = w.1 i []) :
    f z = f w := by
  have hs : (↑(J \ S) : Set V) ⊆ D \ (↑S : Set V) :=
    fun _ hi => ⟨hJ (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  rw [← (h.moves (hz.mono hJ)).constant ((clear_moves (J \ S) z).mono hs),
    ← (h.moves (hw.mono hJ)).constant ((clear_moves (J \ S) w).mono hs)]
  apply congrArg f
  have hm : (↑(J \ S) : Set V) ⊆ (↑J : Set V) := fun _ hi => (mem_sdiff.mp hi).1
  apply hx.unique (hz.trans ((clear_moves _ _).mono hm)) (hw.trans ((clear_moves _ _).mono hm))
  intro i hi
  by_cases h₁ : i ∈ S
  · have h₂ : i ∉ (↑(J \ S) : Set V) := fun hh => (mem_sdiff.mp hh).2 h₁
    exact (((hx.moves hz).fixed (clear_moves _ _) h₂).trans (he i h₁)).trans
      ((hx.moves hw).fixed (clear_moves _ _) h₂).symm
  have h₂ := mem_sdiff.mpr ⟨show i ∈ J from hi,h₁⟩
  exact ((hx.moves hz).cleared h₂).trans ((hx.moves hw).cleared h₂).symm

theorem AllFixed.put (h : AllFixed D S f x) (hx : Perfect N x) (hb : Buffer N D S J)
    (hA : A ⊆ S) (hi : i ∈ D) : f (put J A (shift i x)) = f (put J A x) := by
  have h₁ : (↑J : Set V) ⊆ (↑(insert i J) : Set V) := fun _ hj => mem_insert_of_mem hj
  exact h.agree hx (J:=insert i J)
    (fun _ hk => (mem_insert.mp hk).elim (fun e => e.symm ▸ hi) (fun hj => hb.2.1 hj))
    ((Moves.step (show i ∈ (↑(insert i J) : Set V) from mem_insert_self _ _) _).trans
      ((put_moves (hA.trans hb.1) _).mono h₁))
    ((put_moves (hA.trans hb.1) _).mono h₁) (hx.put_fixed hb hA hi)

end
end Transition.Table

#print axioms Transition.Table.AllFixed.put
