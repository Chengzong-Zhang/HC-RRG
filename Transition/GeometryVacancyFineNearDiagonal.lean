import Transition.GeometryVacancyFineNearLower
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}


def tol (i : ℕ) := 1/((i:ℝ)+1)

theorem tol_pos (i : ℕ) : 0 < tol i := by unfold tol; positivity
theorem tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem diagonal_whp (P : ℕ → ∀ m, Graph m → Prop) (hp : ∀ k, WithHighProbabilityDegree d (P k)) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ WithHighProbabilityDegree d (fun m => P (a m) m) := by
  choose f hf using fun k => hp k (tol k) (tol_pos k)
  let a (m : ℕ) := Nat.findGreatest (fun k => f k ≤ m) m
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (f k)] with m hm hf'
    exact Nat.le_findGreatest hm (show (fun i => f i ≤ m) k from hf')
  refine ⟨a,ha,?_⟩
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((tol_zero.comp ha).eventually (ge_mem_nhds hε))
  refine ⟨max M (f 0),fun m hm he hd => ?_⟩
  have h₁ : f (a m) ≤ m := Nat.findGreatest_spec (P:=fun k => f k ≤ m) (Nat.zero_le m)
    (show (fun i => f i ≤ m) 0 from (le_max_right _ _).trans hm)
  exact (sub_le_sub_left (hM m ((le_max_left _ _).trans hm)) 1).trans (hf (a m) m h₁ he hd)

theorem tree_diagonal (hd : 0 < d) :
    ∃ P : ∀ m, Graph m → Prop, WithHighProbabilityDegree d P ∧
      ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)), Tendsto n atTop atTop →
        (∀ i, P (n i) (G i)) →
        ∀ R, Tendsto (fun i => badRootFraction (G i) R) atTop (𝓝 0) := by
  obtain ⟨a,ha,hP⟩ := diagonal_whp (fun k _ F => badRootFraction F k ≤ tol k)
    (fun k => badRootFraction_whp d k hd (tol_pos k))
  refine ⟨_,hP,?_⟩
  intro n G hn hg R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tol_zero.comp (ha.comp hn)) (Eventually.of_forall fun i => by unfold badRootFraction; positivity) ?_
  filter_upwards [(ha.comp hn).eventually (eventually_ge_atTop R)] with i hi
  exact (badRootFraction_mono (G i) hi).trans (hg i)

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.diagonal_whp
#print axioms Transition.Field.Fine.Refined.tree_diagonal
