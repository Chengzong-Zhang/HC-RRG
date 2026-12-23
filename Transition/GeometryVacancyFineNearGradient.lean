import Transition.GeometryVacancyFineNearSubsequence
import Transition.GeometryVacancyFineNearDiagonal
import Transition.CompactRateAssembly
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}


def lowEvent (d : ℕ) (ε : ℝ) (m : ℕ) (F : Graph m) :=
  ∀ x : ℝ, 0 < x → x ≤ log 1.05 → ∀ f, Mode d F x f →
    weight F x (gradientEnvelope F x f) (fun X => fraction d X < L d+0.25) ≤ ε

/-- Small-gap eigenmodes avoid the low-occupation region under the actual
gradient square tilt. No derivative, profile or initial gap in this input. -/
def GradientLow : Prop :=
  ∀ᶠ d in atTop, ∀ ε : ℝ, 0 < ε → WithHighProbabilityDegree d (lowEvent d ε)

theorem exclusion_of_gradient (h : GradientLow) :
    ∀ᶠ d in atTop, ∃ P, Exclusion d P ∧ WithHighProbabilityDegree d P := by
  filter_upwards [degree_large,event_whp,h] with d q he h
  obtain ⟨A,hA,hA'⟩ := tree_diagonal q.pos
  obtain ⟨r,hr,hR⟩ := diagonal_whp (fun k => lowEvent d (tol k)) (fun k => h _ (tol_pos k))
  refine ⟨fun m F => Refined.Event d m F ∧ A m F ∧ lowEvent d (tol (r m)) m F,
    ⟨fun _ _ hg => hg.1,?_⟩,joint_event he (joint_event hA hR)⟩
  intro n G hn hg
  refine ⟨hA' n G hn (fun k => (hg k).2.1),?_⟩
  intro b t _ hb f hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tol_zero.comp (hr.comp hn)) (Eventually.of_forall fun i => ?_)
    (Eventually.of_forall fun i => (hg i).2.2 _ (hb i).1 (hb i).2 _ (hf i))
  unfold weight mean
  apply sum_nonneg
  intro X _
  exact mul_nonneg (hardCore_pos _ _ (fun _ => exp_pos _) X).le
    (by dsimp only; split <;> first | exact le_rfl | exact sq_nonneg _)

theorem profile_of_gradient (h : GradientLow) (h₀ : BaseGapAtOne) :
    SpectralProfileInput (jointKappa 1000/10) := by
  apply profile_input
  filter_upwards [exclusion_of_gradient h,h₀] with d he hbase
  obtain ⟨P,hP,hg⟩ := he
  exact ⟨P,hP,joint_event hg hbase⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.exclusion_of_gradient
#print axioms Transition.Field.Fine.Refined.profile_of_gradient
