import Transition.PaperProof

namespace HC_RRG
open Classical Filter P8Hardcore Transition Transition.Local Transition.Empirical
open Transition.Empirical.Address Transition.Band MeasureTheory Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

def CompactnessField (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (activity : ℕ → ℝ)
    (ω : ∀ i, Field (G i)) : Prop :=
  let u := RandomMark.uniform n activity
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    Legal (G i) (ω i) ∧ E (G i) (u i) (ω i) = 1 ∧ Angle.I (G i) (u i) (ω i) ≤ C) ∧
  Tendsto (fun i => birthEnergy (G i) (u i) (Angle.rad (G i) (u i) (ω i)) / (n i:ℝ)) atTop (𝓝 0)

private theorem unitAngular_of {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
    {ω : ∀ i, Field (G i)} (hv : ∀ i, 0 < v i) (h : CompactnessField n G v ω) :
    Closing.UnitAngular n G v ω := by
  obtain ⟨⟨C,hC,hfield⟩,hcost⟩ := h
  refine ⟨⟨C,hC,?_⟩,hcost⟩
  filter_upwards [hfield] with i hi
  have hpos : ∀ j, 0 < RandomMark.uniform n v i j := fun _ => hv i
  refine ⟨hi.1,hi.2.1,?_,Angle.I_nonneg _ _ _ hpos,hi.2.2⟩
  simp only [Angle.rad_sq (G i) (RandomMark.uniform n v i) (ω i) hpos]
  exact (Amp.state_E _ _ _).symm.trans hi.2.1

private theorem positive_liminf {F : ℕ → ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ F i) :
    0 < liminf (fun i => (F i : EReal)) atTop := by
  obtain ⟨c,hc,he⟩ := h
  exact (show (0:EReal) < (c:EReal) from EReal.coe_lt_coe_iff.mpr hc).trans_le
    (le_liminf_of_le (h := he.mono fun _ hi => EReal.coe_le_coe_iff.mpr hi))

/-- F.1 in the default interval. The cutoff `none` denotes infinity. -/
def CompactnessDefault : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s bstar, Scale d s → Turn d s bstar →
    ∃ B, WithHighProbabilityDegree d B ∧
      ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ),
        (∀ i, 0 < n i) → Tendsto n atTop atTop → (∀ i j, ((G i).neighborSet j).ncard = d) →
        (∀ᶠ i in atTop, B (n i) (G i)) → RandomMark.Hosts n G →
        (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
        (∀ i, 1/(2*(d:ℝ)) ≤ v i ∧ v i ≤ exp (bstar-(d:ℝ)^(-0.24:ℝ))) →
        ∀ (ω : ∀ i, Field (G i)) (k : ℕ → Option ℕ),
          CompactnessField n G v ω → Bridge.IncreasingCut k →
          0 < liminf (fun i => (Native141.cost (G i) (v i) (ω i) (k i) : EReal)) atTop

/-- F.1 when the homogeneous empirical spin limit is supplied. The occurrence
probabilities in the premise use the fully randomized forward choices. -/
def CompactnessGivenSpin : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, d = q+1 →
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ) (l : ℝ)
      (ω : ∀ i, Field (G i)) (k : ℕ → Option ℕ),
      ∀ hn : ∀ i, 0 < n i, Tendsto n atTop atTop →
        (∀ i j, ((G i).neighborSet j).ncard = d) → RandomMark.Hosts n G →
        (∀ᶠ i in atTop, Table.Lower (G i) (3*Real.sqrt d)) →
        (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
        (∀ i, 1/(2*(d:ℝ)) ≤ v i ∧ v i ≤ 1.05) → Tendsto v atTop (𝓝 l) →
        CompactnessField n G v ω → Bridge.IncreasingCut k →
        ∀ (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
          (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j),
          ∀ (μ : Measure (Address q → Bool)) [IsProbabilityMeasure μ],
            TreeGibbs (tree q) μ l → TreeMarkovLaw (tree q) d μ l →
            (∀ (S : Finset (Address q)) (x : ↑S → Bool),
              InTiltProbability G v (Bridge.angularRad G v ω)
                (fun i X => (fullyRandomCover (hn i) (ρ i) (hρ i) (ho i)
                  (fun j => decide (j ∈ X.val))).freq S x)
                (μ.real {w | readSpin S w = x})) →
            0 < liminf (fun i => (Native141.cost (G i) (v i) (ω i) (k i) : EReal)) atTop

theorem insertionCompactness : CompactnessDefault ∧ CompactnessGivenSpin := by
  constructor
  · unfold CompactnessDefault
    filter_upwards [proposition141_semantic_proved.1,eventually_gt_atTop (0:ℕ)] with d h hd
    intro s bstar hs hb
    obtain ⟨B,hB,hcompact⟩ := h s bstar hs hb
    refine ⟨B,hB,?_⟩
    intro n G v hn hn' hreg he hhost hbad hv ω k hω hk
    have hp (i) : 0 < v i := (show (0:ℝ) < 1/(2*(d:ℝ)) by positivity).trans_le (hv i).1
    have hupper : exp (bstar-(d:ℝ)^(-0.24:ℝ)) ≤ 1.05 := by
      rw [← exp_log (by norm_num : (0:ℝ) < 1.05),exp_le_exp]
      exact (sub_le_self _ (rpow_nonneg (Nat.cast_nonneg _) _)).trans hb.2.1.le
    have hwin (i) : Bridge.FastFamily d bstar (n i) (G i) (v i) :=
      ⟨(hv i).1,(hv i).2.trans hupper,(hv i).2⟩
    exact positive_liminf (hcompact n G v hn hn' hreg he hhost hbad hwin ω (unitAngular_of hp hω) k hk)
  · unfold CompactnessGivenSpin
    filter_upwards [proposition141_semantic_proved.2,eventually_gt_atTop (0:ℕ)] with d h hd
    intro q hq n G v l ω k hn hn' hreg hhost hadj hbad hv hl hω hk ρ hρ ho μ inst hg hm hspin
    have hp (i) : 0 < v i := (show (0:ℝ) < 1/(2*(d:ℝ)) by positivity).trans_le (hv i).1
    exact positive_liminf (h q hq n G v l ω k hn hn' hreg hhost hadj hbad hv hl
      (unitAngular_of hp hω) hk ρ hρ ho μ hg hm hspin)

end
end HC_RRG

#print axioms HC_RRG.insertionCompactness
