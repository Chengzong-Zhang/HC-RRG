import Transition.Proposition141
import Transition.SmallActivityClosingSemantic

namespace Transition

open Classical Filter P8Hardcore Local Empirical MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

namespace Native141

def cost {m : ℕ} (G : Graph m) (z : ℝ) (g : Field G) : Option ℕ → ℝ
  | none => Native91.quadratic G (fun _ => z) g
  | some j => Native18.ordered G z g j

theorem cost_eq {m : ℕ} (G : Graph m) (z : ℝ) (g : Field G) (k : Option ℕ)
    (hg : Legal G g) (hk : ∀ r, k = some r → 1 ≤ r) :
    cost G z g k = Angle.trunc G (fun _ => z) g k := by
  cases k with
  | none =>
    change Native91.quadratic G (fun _ => z) g = _
    rw [Native91.quadratic_eq]
    have he : Native91.clip G g = g := by
      funext i X
      by_cases h : Available G X i
      · exact if_pos h
      exact (if_neg h).trans (hg i X h).symm
    rw [he]
    rfl
  | some r =>
    change Native18.ordered G z g r = _
    rw [Native18.order_eq G z g hg, Trunc.Kt_eq _ _ _ _ (hk r rfl)]
    rfl

theorem lower_of_truncated {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
    {g : ∀ i, Field (G i)} {k : ℕ → Option ℕ} (hg : Closing.UnitAngular n G v g)
    (hk : Bridge.IncreasingCut k)
    (hbound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ Angle.trunc (G i) (RandomMark.uniform n v i) (g i) (k i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ cost (G i) (v i) (g i) (k i) := by
  obtain ⟨c, hc, hb⟩ := hbound
  obtain ⟨C, hC, hunit⟩ := hg.1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb, hunit, hk 1] with i hi hlegal hk'
  exact hi.trans_eq (cost_eq _ _ _ _ hlegal.1 hk').symm

def AllCuts (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ) :=
  ∀ g : ∀ i, Field (G i), Closing.UnitAngular n G v g →
    ∀ k, Bridge.IncreasingCut k → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, c ≤ cost (G i) (v i) (g i) (k i)

def RegularCompact (d : ℕ) (b₁ : ℝ) (B : ∀ m, Graph m → Prop) :=
  ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ),
    (∀ i, 0 < n i) → Tendsto n atTop atTop →
    (∀ i j, ((G i).neighborSet j).ncard = d) →
    (∀ᶠ i in atTop, B (n i) (G i)) → RandomMark.Hosts n G →
    (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
    (∀ i, Bridge.FastFamily d b₁ (n i) (G i) (v i)) → AllCuts n G v

end Native141

def Proposition141Semantic : Prop :=
  (∀ᶠ d : ℕ in atTop, ∀ s b₁, Scale d s → Turn d s b₁ →
    ∃ B, WithHighProbabilityDegree d B ∧ Native141.RegularCompact d b₁ B) ∧
  ∀ᶠ d : ℕ in atTop, CompactnessWithHomogeneousSpinAt Native141.cost d

theorem proposition141_semantic_of (h : Proposition141) : Proposition141Semantic := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1] with d hd s b₁ hs hb
    obtain ⟨B, hB, hc⟩ := hd s b₁ hs hb
    refine ⟨B, hB, ?_⟩
    intro n G v hn hn' hreg hB' hhost hbad hv g hg k hk
    exact Native141.lower_of_truncated hg hk (hc n G v hn hn' hreg hB' hhost hbad hv g hg k hk)
  filter_upwards [h.2] with d hd
  intro q hq n G v l g k hn hn' hreg hh hG hbad hv hl hg hk ρ hρ ho μ _ hGibbs hMarkov hspin
  exact Native141.lower_of_truncated hg hk
    (hd q hq n G v l g k hn hn' hreg hh hG hbad hv hl hg hk ρ hρ ho μ hGibbs hMarkov hspin)

end
end Transition

#print axioms Transition.proposition141_semantic_of
