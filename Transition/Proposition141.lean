import Transition.TableCompactAssembly
import Transition.FastCompactRegular

namespace Transition

open Classical Filter P8Hardcore Band Empirical Address MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- The conditional-spin formulation of §14.1. The second-energy cutoff
can be absent at any index, including every index. -/
def CompactnessWithHomogeneousSpinAt
    (cost : ∀ {m}, (G : Graph m) → ℝ → Local.Field G → Option ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ (q : ℕ), d = q + 1 →
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ) (l : ℝ)
      (g : ∀ i, Local.Field (G i)) (k : ℕ → Option ℕ),
      ∀ hn : ∀ i, 0 < n i, Tendsto n atTop atTop →
        (∀ i j, ((G i).neighborSet j).ncard = d) → RandomMark.Hosts n G →
        (∀ᶠ i in atTop, Table.Lower (G i) (3 * Real.sqrt d)) →
        (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
        (∀ i, 1/(2*(d:ℝ)) ≤ v i ∧ v i ≤ 1.05) → Tendsto v atTop (𝓝 l) →
        Closing.UnitAngular n G v g → Bridge.IncreasingCut k →
        ∀ (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
          (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j),
          ∀ (μ : Measure (Address q → Bool)) [IsProbabilityMeasure μ],
            TreeGibbs (tree q) μ l → TreeMarkovLaw (tree q) d μ l →
            (∀ (S : Finset (Address q)) (x : ↑S → Bool),
              InTiltProbability G v (Bridge.angularRad G v g)
                (fun i X => (fullyRandomCover (hn i) (ρ i) (hρ i) (ho i)
                  (fun j => decide (j ∈ X.val))).freq S x)
                (μ.real {w | readSpin S w = x})) →
            ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
              c ≤ cost (G i) (v i) (g i) (k i)

def CompactnessWithHomogeneousSpin (d : ℕ) : Prop :=
  CompactnessWithHomogeneousSpinAt (fun G z g k => Angle.trunc G (fun _ => z) g k) d

def Proposition141 : Prop :=
  Bridge.FastCompact ∧ ∀ᶠ d : ℕ in atTop, CompactnessWithHomogeneousSpin d

theorem proposition141_of_markedTree (h : ∀ᶠ d in atTop, Table.ExcludesMarkedTree d) :
    Proposition141 := by
  have hbad : ∀ᶠ d in atTop, ¬ Table.BadLimit d := h.mono fun _ hd => Table.no_badLimit_of_markedTree hd
  refine ⟨fastCompact_of_no_badLimit hbad, ?_⟩
  filter_upwards [h, eventually_ge_atTop (3 : ℕ)] with d hd hthree
  intro q hq n G v l g k hn hn' hreg hh hG hbad hv hl hg hk ρ hρ ho μ _ hGibbs hMarkov hspin
  subst d
  exact Table.compact_of_homogeneous_spin hthree hd hn hn' (fun i j => (hreg i j).le) hh
    (hG.mono fun _ hi => Table.lower_of_three_sqrt hi) ρ hρ ho hbad hv hl hg hk hGibbs hMarkov hspin

end
end Transition

#print axioms Transition.proposition141_of_markedTree
