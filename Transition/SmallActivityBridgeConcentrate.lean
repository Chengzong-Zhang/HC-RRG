import Transition.SmallActivityBridgeMarkov
import Transition.SmallActivityBridgeUnique
namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local MeasureTheory
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 2000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
variable {o : V}
variable {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z : ℕ → ℝ} {l : ℝ}
  {u : ∀ i, State (G i) → ℝ}
  {c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val))}

def InTiltProbability (G : ∀ i, Graph (n i)) (z : ℕ → ℝ) (u : ∀ i, State (G i) → ℝ)
    (F : ∀ i, State (G i) → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => mean (law (G i) (z i))
    (fun X => if ε ≤ |F i X-a| then (u i X)^2 else 0)) atTop (𝓝 0)

theorem SelectMarkov.exists (h : SelectMarkov n G T N o z l u c)
    (hu : ∀ i, normSq (law (G i) (z i)) (u i) = 1) :
    ∃ ν : Measure (V → Bool), IsProbabilityMeasure ν ∧ TreeGibbs T ν l ∧ TreeMarkovLaw T d ν l := by
  obtain ⟨_,_,_,_,ν,hν,_,hg,hm⟩ := h (fun _ _ => True) 1 zero_lt_one
    (Eventually.frequently (Eventually.of_forall fun i => by simpa only [if_true] using (hu i).ge))
  exact ⟨ν,hν,hg,hm⟩

theorem SelectMarkov.concentrate (h : SelectMarkov n G T N o z l u c)
    (hT : T.IsTree) (hl : 0 ≤ l) (hz : ∀ i, 0 < z i)
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν] (hm : TreeMarkovLaw T d ν l)
    (F : ∀ i, State (G i) → ℝ) (a : ℝ)
    (hF : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ X : ∀ k, State (G (φ k)),
      CoverLimit (G':=fun k => G (φ k)) (n':=n ∘ φ)
        (s':=fun k i => decide (i ∈ (X k).val)) N o (fun k => c (φ k) (X k)) ν id →
      Tendsto (fun k => F (φ k) (X k)) atTop (𝓝 a)) :
    InTiltProbability G z u F a := by
  intro ε he
  let E := fun i X => ε ≤ |F i X-a|
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun i => hb.trans_le ?_,?_⟩
  · refine sum_nonneg fun X _ => mul_nonneg (hardCore_pos _ _ (fun _ => hz i) X).le ?_
    dsimp only
    split <;> positivity
  intro η hη
  apply Classical.byContradiction
  intro hfail
  have hmass : ∃ᶠ i in atTop, η ≤ mean (law (G i) (z i))
      (fun X => if E i X then (u i X)^2 else 0) := by
    rw [Filter.Frequently]
    intro hpos
    apply hfail
    filter_upwards [hpos] with i hi
    refine lt_of_eq_of_lt ?_ (lt_of_not_ge hi)
    unfold mean
    exact sum_congr rfl fun X _ => by
      by_cases h : E i X
      · unfold E at h
        simp only [E,if_pos h]
      · unfold E at h
        simp only [E,if_neg h]
  obtain ⟨φ,hφ,X,hX,ν',hν',hlim,_,hm'⟩ := h E η hη hmass
  letI := hν'
  have heq := TreeLaw.unique hT hl hm' hm
  subst ν'
  obtain ⟨k,hk⟩ := ((Metric.tendsto_nhds.mp (hF φ hφ X hlim)) ε he).exists
  rw [Real.dist_eq] at hk
  exact not_le_of_gt hk (hX k)
end
end Transition.Empirical
#print axioms Transition.Empirical.SelectMarkov.concentrate