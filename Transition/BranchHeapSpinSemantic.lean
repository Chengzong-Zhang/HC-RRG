import Transition.BranchHeapZero
import Transition.BranchHeapSemantic
namespace Transition.BranchHeap
open Classical MeasureTheory Function Real Band
noncomputable section
set_option maxHeartbeats 1000000

theorem ports_countable {V : Type} {d : ℕ} {G : SimpleGraph V} {N : V → Fin d → V}
    (h : TreePorts G N) (hc : G.Connected) : Countable V := by
  let o := Classical.choice hc.nonempty
  have walk {x y : V} (w : G.Walk x y) : ∃ L : List (Fin d), L.foldl N x = y := by
    induction w with
    | nil => exact ⟨[],rfl⟩
    | @cons u v w hu _ ih =>
      obtain ⟨i,hi⟩ := h.complete u v hu
      obtain ⟨L,hL⟩ := ih
      exact ⟨i::L,by rw [List.foldl_cons,hi,hL]⟩
  have hs : Surjective (fun L : List (Fin d) => L.foldl N o) :=
    fun x => walk (hc o x).some
  exact hs.countable

/-- Lemma 13.1, with a regular tree and its homogeneous Gibbs spin law.
The statement requires neither a record space nor separate reversibility,
countability, boundary mixing, or a priori spectral gap assumptions. -/
def Lemma131SpinSemantic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B, ∀ l : ℝ, 0 < l → l ≤ 1.05 →
    ∀ {V : Type} (G : SimpleGraph V) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ],
    G.IsTree → (∀ v, (G.neighborSet v).ncard = b+1) →
    TreeGibbs G μ l → TreeMarkovLaw G (b+1) μ l →
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q/(1-q) = l*(1-q)^b ∧
      (l < 1/(log (b+1))^2 → ProductConclusion b l q 4) ∧
      (1/(log (b+1))^2 ≤ l → ProductConclusion b l q ((1+ε)/log (b+1)))

theorem spin_of_semantic (h : Lemma131Semantic) : Lemma131SpinSemantic := by
  intro ε hε
  obtain ⟨B,hB⟩ := h ε hε
  refine ⟨B,?_⟩
  intro b hb l hl hu V G μ _ hT hreg hg hm
  obtain ⟨N,hN,a,_⟩ := regular_tree_shape hT (Nat.succ_pos b) hreg
  haveI := ports_countable hN hT.1
  haveI : IsProbabilityMeasure (μ.map (Pure.lift N)) :=
    isProbabilityMeasure_map (Pure.lift_meas N).aemeasurable
  exact hB b hb l hl hu G N a _ hN hT (Pure.lifted_reversible hN (hN.gibbs_iff.mp hg) hl)
    (by rw [Pure.project]; exact hm)

theorem lemma131_spin_semantic_proved : Lemma131SpinSemantic :=
  spin_of_semantic lemma131_semantic_proved

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.lemma131_spin_semantic_proved
