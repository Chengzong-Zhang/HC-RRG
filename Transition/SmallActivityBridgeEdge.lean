import Transition.SmallActivityBridgeLp
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
section Finite
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}

def Paired (N : V → Fin d → V) (i j : V) := ∃ k, N i k = j ∨ N j k = i

def EdgeTest (N : V → Fin d → V) (F : V → V → Record V → ℝ) :=
  (∀ i j, Continuous (F i j)) ∧
    ∀ {m} (G : Graph m) (g : Field G) (R : State G → ℝ) {W : Type} [Fintype W]
      (π : W → V → Fin m), (∀ a, Covers N G (π a)) →
      ∃ Y : State G → Fin m → Fin m → ℝ, ∀ s : State G × W, ∀ i j, Paired N i j →
        F i j (draw G g R π s) = Y s.1 (π s.2 i) (π s.2 j)

def Out (N : V → Fin d → V) (o : V) (F : V → V → Record V → ℝ) (t : Record V) :=
  ∑ j, F o (N o j) t

def rev (F : V → V → Record V → ℝ) := fun i j => F j i

theorem finite_rev (hu : Uniform p π o) (hπ : ∀ a, Covers N G (π a))
    {F : V → V → Record V → ℝ} (hF : EdgeTest N F)
    (w : ℝ) (g : Field G) (R : State G → ℝ) :
    mean (weights G w R p) (fun s => Out N o F (draw G g R π s)) =
    mean (weights G w R p) (fun s => Out N o (rev F) (draw G g R π s)) := by
  obtain ⟨Y,hY⟩ := hF.2 G g R π hπ
  have h₁ (s : State G × W) : Out N o F (draw G g R π s) =
      rateAdj G (Y s.1 (π s.2 o)) (π s.2 o) := by
    refine Eq.trans ?_ ((hπ s.2).sum o (Y s.1 (π s.2 o)))
    exact sum_congr rfl fun j _ => hY s _ _ ⟨j,Or.inl rfl⟩
  have h₂ (s : State G × W) : Out N o (rev F) (draw G g R π s) =
      rateAdj G (fun j => Y s.1 j (π s.2 o)) (π s.2 o) := by
    refine Eq.trans ?_ ((hπ s.2).sum o (fun j => Y s.1 j (π s.2 o)))
    exact sum_congr rfl fun j _ => hY s _ _ ⟨j,Or.inr rfl⟩
  simp only [h₁,h₂]
  rw [average_projected G w R hu (fun X i => rateAdj G (Y X i) i),
    average_projected G w R hu (fun X i => rateAdj G (fun j => Y X j i) i)]
  apply congrArg (mean _)
  funext X
  dsimp only [rateAdj,adjacencyEntry]
  rw [sum_comm]
  refine congrArg (· / (m:ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  exact congrArg (· * Y X j i) (if_congr ⟨fun h => h.symm,fun h => h.symm⟩ rfl rfl)

end Finite
section Seq
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}

def Balanced (N : V → Fin d → V) (o : V) (ν : Measure (Record V)) :=
  ∀ F, EdgeTest N F → (∫ t, Out N o F t ∂ν) = ∫ t, Out N o (rev F) t ∂ν

theorem DrawLimit.balanced (h : DrawLimit G v g R p π φ ν)
    (hπ : ∀ i a, Covers N (G i) (π i a)) (hu : ∀ i, Uniform (p i) (π i) o) :
    Balanced N o ν := by
  intro F hF
  have h₁ : Continuous (Out N o F) := continuous_finset_sum _ fun _ _ => hF.1 _ _
  have h₂ : Continuous (Out N o (rev F)) := continuous_finset_sum _ fun _ _ => hF.1 _ _
  exact tendsto_nhds_unique_of_eventuallyEq (h _ h₁) (h _ h₂) (Eventually.of_forall fun i =>
    finite_rev (hu _) (hπ _) hF _ _ _)
end Seq
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.balanced