import Transition.TablePool
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}



def orbitAvg (T : SimpleGraph V) (N : V → Fin d → V) (l : ℝ) (J : Finset V)
    (o : V) (x : Record V) :=
  ∑ A ∈ J.powerset, (frame N J A).indicator (localMean T l J A (mark o)) x

theorem avg_measurable [Countable V] (T : SimpleGraph V) (N : V → Fin d → V) (l : ℝ)
    (J : Finset V) (o : V) : Measurable (orbitAvg T N l J o) := by
  refine Finset.measurable_sum _ fun A _ => Measurable.indicator ?_ (frame_measurable _ _ _)
  unfold localMean mean
  refine Finset.measurable_sum _ fun X _ => measurable_const.mul ?_
  exact ((mark_scalar N).1 o).measurable.comp (put_measurable _ _)

theorem avg_eq (T : SimpleGraph V) (l : ℝ) (o : V) (ha : x ∈ frame N J A) :
    orbitAvg T N l J o x = localMean T l J A (mark o) x := by
  have h : A ⊆ J := by rw [← show active N J x = A from ha];exact filter_subset _ _
  unfold orbitAvg
  rw [sum_eq_single_of_mem A (mem_powerset.mpr h) (fun a _ he =>
    Set.indicator_of_not_mem (show x ∉ frame N J a from fun hh => he ((show active N J x = a from hh).symm.trans ha)) _),
    Set.indicator_of_mem ha]

theorem Perfect.avg_fixed (hx : Perfect N x) (T : SimpleGraph V) (l : ℝ) (o : V)
    (hz : Moves (↑J) x z) :
    orbitAvg T N l J o z = orbitAvg T N l J o x := by
  have ha : x ∈ frame N J (active N J x) := rfl
  rw [avg_eq T l o ((hx.frame_moves hz).mpr ha),avg_eq T l o ha]
  simp only [localMean,chart,put,hx.clear_same hz]

theorem Bounded.move (hx : Bounded B x) (hz : Moves D x z) : Bounded B z := by
  obtain ⟨L,_,rfl⟩ := hz
  exact fun i M => hx i (L++M)

theorem abs_average {W : Type} [inst : Fintype W] (u : W → ℝ) (F : W → ℝ)
    (hp : ∀ i, 0 < u i) (hs : ∑ i, u i = 1) (hF : ∀ i, |F i| ≤ B) : |mean u F| ≤ B := by
  unfold mean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, u i * B := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (hp i)]
      exact mul_le_mul_of_nonneg_left (hF i) (hp i).le
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem Bounded.mark_bound (hx : Bounded B x) (o : V) : |mark o x| ≤ B := hx o []

def canonicalStates {W : Type} [Fintype W] (G : SimpleGraph W) : Fintype (State G) := inferInstance

theorem hardCore_average {W : Type} [Fintype W] (G : SimpleGraph W) (hl : 0 < l)
    (inst : Fintype (State G)) (F : State G → ℝ) (hF : ∀ X, |F X| ≤ B) :
    |@mean _ inst (hardCore G (fun _ => l)) F| ≤ B := by
  rw [show inst = canonicalStates G from Subsingleton.elim _ _]
  exact abs_average (W:=State G) (inst:=canonicalStates G) (hardCore G (fun _ => l)) F
    (hardCore_pos G (fun _ => l) (fun _ => hl))
    (hardCore_sum G (fun _ => l) (fun _ => hl.le)) hF

set_option maxHeartbeats 200000 in
theorem local_bound (T : SimpleGraph V) (hl : 0 < l) (o : V)
    (ha : A ⊆ J) (hx : Bounded B x) :
    |localMean T l J A (mark o) x| ≤ B := by
  have hX (X : Slice T A) : |mark o (chart J X x)| ≤ B := by
    have h : Bounded B (chart J X x) := hx.move (put_moves ((points_sub X).trans ha) x)
    exact h.mark_bound o
  unfold localMean
  exact hardCore_average (panel T A) hl inferInstance (fun X : Slice T A => mark o (chart J X x)) hX

theorem avg_bound (T : SimpleGraph V) (N : V → Fin d → V) (hl : 0 < l)
    (J : Finset V) (o : V) (hx : Bounded B x) : |orbitAvg T N l J o x| ≤ B := by
  have h := avg_eq T l o (show x ∈ frame N J (active N J x) from rfl)
  exact (congrArg abs h).le.trans
    (local_bound T hl o (show active N J x ⊆ J from filter_subset _ _) hx)

end
end Transition.Table

#print axioms Transition.Table.avg_bound
#print axioms Transition.Table.Perfect.avg_fixed
