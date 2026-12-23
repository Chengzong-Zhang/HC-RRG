import Transition.EmpiricalAddressRandom
import Transition.EmpiricalTiltSupport

namespace Transition.Empirical

open Classical Filter Finset MeasureTheory Band P8Hardcore Address Field.Fine.Refined
open scoped Topology Transition.Empirical
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance high] Small.stateFintype

variable {q : ℕ}

theorem fullyRandom_cylinderError {m : ℕ} {G : Graph m} (hm : 0 < m)
    (ρ : Fin m → Address q → Fin m)
    (hρ : ∀ j, Covers neighbor G (ρ j)) (ho : ∀ j, ρ j root = j) (s : Fin m → Bool)
    (z : ℝ) (v : Address q) (S : Finset (Address q)) (x : ↑S → Bool) :
    let R := coverCoordinates (scope neighbor v S)
    cylinderError neighbor z v x (empiricalLaw (fullyRandomCover hm ρ hρ ho s)) =
      mean (finiteShuffleWeight (R := R)) (fun w =>
        residualAvg neighbor z (fun j => ρ j ∘ shuffle (fillShuffle R w)) s v S x) := by
  intro R
  let c := fullyRandomCover hm ρ hρ ho s
  letI := c.space
  let F := delta neighbor z v x
  rw [cylinderError_eq_integral]
  change (∫ w, F (readSpin (scope neighbor v S) w) ∂c.law.map (fun w => s ∘ c.proj w)) = _
  have hF : Measurable (fun w : Address q → Bool => F (readSpin (scope neighbor v S) w)) :=
    (measurable_of_finite F).comp (measurable_pi_lambda _ fun j => measurable_pi_apply j.val)
  rw [integral_map c.spin_measurable.aemeasurable hF.aestronglyMeasurable]
  simpa only [F, delta_read, residualAvg] using
    fullyRandomCover_integral hm ρ hρ ho s (scope neighbor v S) F

variable {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z : ℕ → ℝ} {l : ℝ}
  {u : ∀ i, State (G i) → ℝ}

theorem gradient_density_formula {m : ℕ} (F : Graph m) (hm : 0 < m)
    (x : ℝ) (f : State F → ℝ) (X : State F) :
    Field.Fine.Refined.density F x (gradientEnvelope F x f) X =
      law F (Real.exp x) X * (∑ i, if h : Available F X i then
        Real.exp x * (f (insertState F X i h) - f X)^2 else 0) /
        ((m : ℝ) * (1 + Real.exp x) * gap F (Real.exp x)) := by
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hgap : 0 < gap F (Real.exp x) := by
    rw [Small.gap_bridge]
    exact gap_positive_general F (Real.exp_pos x)
  have hγ : 0 < (m : ℝ) * (1 + Real.exp x) * gap F (Real.exp x) :=
    mul_pos (by positivity) hgap
  unfold Field.Fine.Refined.density gradientEnvelope
  rw [div_pow, Real.sq_sqrt hγ.le, Angle.rad_sq F _ _ (fun _ => Real.exp_pos _), ← mul_div_assoc]
  congr 2
  unfold Amp.Q Amp.mass
  apply sum_congr rfl
  intro i _
  by_cases hi : Available F X i <;> simp [birthGradient, hi]

theorem fullyRandomTilt_gibbs (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hdeg : ∀ i, Local.DegreeLE (G i) (q + 1))
    (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
    (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hz : Tendsto (fun i => Real.exp (z i)) atTop (𝓝 l))
    (hu : ∀ i, normSq (law (G i) (Real.exp (z i))) (u i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => Real.exp (z i)) (u i) / (n i : ℝ))
      atTop (𝓝 0))
    {μ : ProbabilityMeasure (ProbabilityMeasure (Address q → Bool))}
    (hμ : Tendsto (fun i => empiricalTilt (G i) (z i) (u i) (hu i) (fun X =>
      fullyRandomCover (hn i) (ρ i) (hρ i) (ho i) (fun j => decide (j ∈ X.val)))) atTop (𝓝 μ)) :
    Filter.Eventually (fun π : ProbabilityMeasure (Address q → Bool) =>
      TreeGibbs (tree q) (π : Measure _) l) (ae (μ : Measure (ProbabilityMeasure (Address q → Bool)))) := by
  let c i (X : State (G i)) :=
    fullyRandomCover (hn i) (ρ i) (hρ i) (ho i) (fun j => decide (j ∈ X.val))
  have hT := isTree q
  have hN : TreePorts (tree q) (neighbor (q := q)) :=
    ⟨neighbor_adj, neighbor_injective, neighbor_onto⟩
  have hl : 0 ≤ l := ge_of_tendsto hz (Eventually.of_forall fun _ => Real.exp_nonneg _)
  refine empiricalTilt_gibbs_of_vanishing hT hN hl c hu ?_ hμ
  intro v S x ε hε
  refine cylinderError_weight_vanish c hz v S x hε ?_
  let B := insert v S
  let p (w : Address q) : (tree q).Walk root w := (hT.1 root w).some
  let r := ∑ w ∈ B, (p w).length
  have hwalk (w : Address q) (hw : w ∈ B) : ∃ p : (tree q).Walk root w, p.length ≤ r :=
    ⟨p w, single_le_sum (f := fun j => (p j).length) (fun _ _ => Nat.zero_le _) hw⟩
  have hv := hwalk v (mem_insert_self _ _)
  have hS : ∀ w ∈ S, ∃ p : (tree q).Walk root w, p.length ≤ r :=
    fun w hw => hwalk w (mem_insert_of_mem hw)
  refine cover_error_vanish hn' he (hbad r) (fun i => ?_) (((q+1+1)^r : ℕ) : ℝ)
    ((q+1+1)^(max (r+r) 1)) ?_
  · exact sum_nonneg fun X _ => mul_nonneg (hardCore_pos _ _ (fun _ => Real.exp_pos _) X).le
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  intro t ht i
  letI : Nonempty (Fin (n i)) := Fin.pos_iff_nonempty.mp (hn i)
  let R := coverCoordinates (scope neighbor v S)
  let P (w : ∀ j : R, PermutationAt q j.val) (j : Fin (n i)) :=
    ρ i j ∘ shuffle (fillShuffle R w)
  exact mixed_cover_residual_bound (o := root) (r := r) hN (hdeg i) _ (finiteShuffleWeight_probability R) P
    (fun w j => shuffled_cover (hρ i j) (fillShuffle R w)) (fun w j => ho i j) (c i)
    v x hv hS (Real.exp_pos _) (u i) (hu i)
    (fun X => fullyRandom_cylinderError (hn i) (ρ i) (hρ i) (ho i)
      (fun j => decide (j ∈ X.val)) (Real.exp (z i)) v S x) ht

theorem fullyRandom_eigen_limits (hL : 2 ≤ L (q + 1))
    {P : ∀ m, Graph m → Prop} (hP : Table.SequenceExclusion (q + 1) P)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hreg : ∀ i j, ((G i).neighborSet j).ncard = q + 1)
    (hgraphs : ∀ᶠ i in atTop, P (n i) (G i))
    (hhost : RandomMark.Hosts n G)
    (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
    (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    {b : ℝ} (hz : Tendsto z atTop (𝓝 b)) (hwindow : ∀ i, 0 ≤ z i ∧ z i ≤ Real.log 1.05)
    (hu : ∀ i, normSq (law (G i) (Real.exp (z i))) (u i) = 1)
    (heig : ∀ i X, step (heatBath (G i) (Real.exp (z i))) (u i) X =
      (1 - gap (G i) (Real.exp (z i))) * u i X)
    (hgap : Tendsto (fun i => clockScale (V := Fin (n i)) (z i) *
      gap (G i) (Real.exp (z i))) atTop (𝓝 0)) :
    let c i (X : State (G i)) :=
      fullyRandomCover (hn i) (ρ i) (hρ i) (ho i) (fun j => decide (j ∈ X.val))
    let g i := gradientEnvelope (G i) (z i) (u i)
    ∃ hg : ∀ i, normSq (law (G i) (Real.exp (z i))) (g i) = 1,
      (∀ μ, Tendsto (fun i => empiricalTilt (G i) (z i) (u i) (hu i) (c i)) atTop (𝓝 μ) →
        Filter.Eventually (fun π : ProbabilityMeasure (Address q → Bool) =>
          TreeGibbs (tree q) (π : Measure _) (Real.exp b))
          (ae (μ : Measure (ProbabilityMeasure (Address q → Bool))))) ∧
      (∀ μ, Tendsto (fun i => empiricalTilt (G i) (z i) (g i) (hg i) (c i)) atTop (𝓝 μ) →
        Filter.Eventually (fun π : ProbabilityMeasure (Address q → Bool) =>
          TreeGibbs (tree q) (π : Measure _) (Real.exp b))
          (ae (μ : Measure (ProbabilityMeasure (Address q → Bool)))) ∧
        ∀ π : ProbabilityMeasure (Address q → Bool),
          TreeMarkovLaw (tree q) (q + 1) (π : Measure _) (Real.exp b) →
            (μ : Measure (ProbabilityMeasure (Address q → Bool))) {π} = 0) := by
  intro c g
  have hdeg (i : ℕ) : Local.DegreeLE (G i) (q + 1) := fun j => (hreg i j).le
  have hexp (i : ℕ) : Real.exp (z i) ≤ 1.05 :=
    (Real.exp_le_exp.mpr (hwindow i).2).trans_eq (Real.exp_log (by norm_num))
  have hE (i : ℕ) := eigenTilt_energy (G i) (hn i) (hdeg i) (u i) (hu i) (heig i)
  have hact : Tendsto (fun i => Real.exp (z i)) atTop (𝓝 (Real.exp b)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hz
  have hlimact := le_of_tendsto hact (Eventually.of_forall hexp)
  refine ⟨fun i => (hE i).1, ?_, ?_⟩
  · intro μ hμ
    apply fullyRandomTilt_gibbs hn hn' hdeg ρ hρ ho hbad hact hu _ hμ
    exact energy_per_vertex_vanish hn' (fun i => (hE i).2.1.trans (add_le_add_left (hexp i) 1))
  intro μ hμ
  refine ⟨fullyRandomTilt_gibbs hn hn' hdeg ρ hρ ho hbad hact (fun i => (hE i).1)
    (energy_per_vertex_vanish hn' (fun i => (hE i).2.2.trans
      (mul_le_mul_of_nonneg_right (hexp i) (by positivity)))) hμ, ?_⟩
  intro π hπ
  exact homogeneous_atom_of_rare hL hlimact (fun i => (hE i).1) c hμ
    (hP n G z u hn hn' hreg hgraphs hhost hbad hwindow hu heig hgap) hπ

end
end Transition.Empirical

#print axioms Transition.Empirical.fullyRandomTilt_gibbs
#print axioms Transition.Empirical.fullyRandom_eigen_limits
