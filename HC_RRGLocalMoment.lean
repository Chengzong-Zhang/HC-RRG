import Transition.SmallActivityLemma171

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

variable {n : ℕ} (G : Graph n) (z : ℝ) (f : State G → ℝ)

/-- The local second moment under the law with density `f^2` relative to the Gibbs law. -/
def localRelativeMoment (r : ℕ) : ℝ :=
  ∑ X, (f X^2 * Native91.law G (fun _ => z) X) *
    ∑ i, (Native151.U G z f i X)^2 *
      ∑ j ∈ univ.filter (fun j => ∃ p : G.Walk i j, p.length ≤ r),
        (Native151.U G z f j X)^2

/-- The second energy over ordered pairs of legal, distinct, nonadjacent
insertions whose ambient graph distance is at most `r`. -/
def localOrderedEnergy (r : ℕ) : ℝ :=
  ∑ X, Native91.law G (fun _ => z) X *
    ∑ i, ∑ j ∈ univ.filter (fun j => ∃ p : G.Walk i j, p.length ≤ r),
      if Available G X i then
        if hj : Available G X j then
          if i ≠ j ∧ ¬ G.Adj i j then z*z *
            (Native171.grad G f i (insertState G X j hj) - Native171.grad G f i X)^2 else 0
        else 0
      else 0

private theorem localOrderedEnergy_eq (r : ℕ) : localOrderedEnergy G z f r = Native171.H G z f r := by
  unfold localOrderedEnergy Native171.H
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  by_cases hp : i ≠ j ∧ ¬ G.Adj i j
  · by_cases hj : Available G X j
    · by_cases hi : Available G X i
      · simp [hp,hj,hi]
      have hi' : ¬ Available G (insertState G X j hj) i :=
        fun h => hi ((available_insert_iff G X j i hj).mp h).2.2
      simp [hp,hj,hi,hi',Native171.grad]
    by_cases hi : Available G X i <;> simp [hp,hj,hi]
  by_cases hi : Available G X i <;> by_cases hj : Available G X j <;> simp [hp,hj,hi]

/-- Revised G.3. Both constants are uniform over all fixed radii. The graph
hypothesis is the two eventual local-ball and small-set conditions of the paper. -/
def LocalSecondMoment : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) → Native171.graphs n G →
      (∀ᶠ k in atTop, Native151.data (G k) (z k) (f k) d (α k) (t k)) →
      ∀ r : ℕ, 1 ≤ r →
        let A := fun k => Native151.D (G k) (z k) (f k)
        limsup (fun k => localRelativeMoment (G k) (z k) (f k) r / A k) atTop ≤ C ∧
          limsup (fun k => localOrderedEnergy (G k) (z k) (f k) r / A k) atTop ≤ C'

theorem localSecondMoment : LocalSecondMoment := by
  intro d hd
  obtain ⟨C,C',hC,hC',h⟩ := lemma171_semantic_proved d hd
  refine ⟨C,C',hC,hC',?_⟩
  intro n G z α f t hn hα hg he r hr
  simpa only [localRelativeMoment, Native171.localMoment, localOrderedEnergy_eq] using
    h n G z α f t hn hα hg he r hr

end
end HC_RRG

#print axioms HC_RRG.localSecondMoment
