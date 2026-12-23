import Transition.GeometryVacancyFineNearLowCompact
import Transition.SmallActivityBridgeCompactMarkov
import Transition.SmallActivityBridgeWhp
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1700000
open Spread Local Band Empirical MeasureTheory Bridge
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {κ s b : ℝ} {A : ∀ m, Graph m → Prop}


def rootWeight (n : ℕ → ℕ) (i : ℕ) (_ : Fin (n i)) := 1/(n i:ℝ)

/-- A genuine violating limit from normalised regular host roots. -/
def BadLimit (d : ℕ) : Prop :=
  ∃ V : Type, ∃ _ : Countable V, ∃ _ : Infinite V,
  ∃ (T : SimpleGraph V) (N : V → Fin d → V) (o : V)
    (ν : Measure (Record V)) (B : ℝ) (y : ℕ → ℝ),
    T.IsTree ∧ TreePorts T N ∧ (∀ j, (T.neighborSet j).ncard = d) ∧
    Counterexample T N o ν (WeakSpectral.cost d) B y ∧
    1/(2*(d:ℝ)) ≤ y 0 ∧ y 0 ≤ 1.05 ∧
    TreeGibbs T (ν.map spins) (y 0) ∧ TreeMarkovLaw T d (ν.map spins) (y 0) ∧
    ∃ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ)
      (π : ∀ i, Fin (n i) → V → Fin (n i))
      (f : ∀ i, Field (G i)) (R : ∀ i, State (G i) → ℝ) (ψ : ℕ → ℕ),
      (∀ i, 0 < n i) ∧ Tendsto n atTop atTop ∧
      (∀ i j, ((G i).neighborSet j).ncard = d) ∧
      (∀ i, 1/(2*(d:ℝ)) ≤ v i ∧ v i ≤ 1.05) ∧
      (∀ᶠ i in atTop, Lower (G i) (WeakSpectral.cost d)) ∧
      (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) ∧
      (∀ i a, Covers N (G i) (π i a)) ∧ (∀ i j, π i j o = j) ∧
      (∀ i, Uniform (rootWeight n i) (π i) o) ∧ (∀ i, IsProbability (rootWeight n i)) ∧
      StrictMono ψ ∧ DrawLimit G v f R (rootWeight n) π ψ ν

theorem address_infinite {j : ℕ} (hj : 0 < j) : Infinite (Address j) := by
  let f := fun m => @Address.branch j 0 (List.replicate m ⟨0,hj⟩)
  apply Infinite.of_injective f
  intro a b h
  simpa [f,Address.depth] using congrArg Address.depth h

theorem root_probability (hn : ∀ i, 0 < n i) (i : ℕ) :
    IsProbability (rootWeight n i) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (hn i)
  refine ⟨fun _ => by unfold rootWeight;positivity,?_⟩
  simp [rootWeight,hp.ne']

theorem root_uniform {V : Type} {o : V} {π : ∀ i, Fin (n i) → V → Fin (n i)}
    (h : ∀ i j, π i j o = j) (i : ℕ) : Uniform (rootWeight n i) (π i) o := by
  intro f
  simp only [mean,h,rootWeight]
  rw [← mul_sum,one_div,div_eq_mul_inv,mul_comm]
end
end Transition.Table
#print axioms Transition.Table.root_probability
#print axioms Transition.Table.address_infinite
