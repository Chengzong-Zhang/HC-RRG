import Transition.GeometryVacancyFineNearAddress
import Transition.GeometryVacancyFineNearTheorem
import Transition.GeometryWindow
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1700000
open Spread Local Band Empirical MeasureTheory Bridge
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {κ s b : ℝ} {A : ∀ m, Graph m → Prop}


theorem tree_for_hosts (hd : 3 ≤ d) (hreg : ∀ i j, ((G i).neighborSet j).ncard = d) :
    ∃ V : Type, ∃ _ : Countable V, ∃ _ : Infinite V,
    ∃ (T : SimpleGraph V) (N : V → Fin d → V) (o : V) (π : ∀ i, Fin (n i) → V → Fin (n i)),
      T.IsTree ∧ TreePorts T N ∧ (∀ j, (T.neighborSet j).ncard = d) ∧
      (∀ i a, Covers N (G i) (π i a)) ∧ (∀ i j, π i j o = j) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  choose ports hp using fun k => regular_tree_ports (G := G k) (Nat.succ_pos q) (hreg k)
  choose a ha using fun k => show ∃ a : Forward (ports k), True from
    let ⟨a⟩ := (hp k).forward
    ⟨a,trivial⟩
  exact ⟨Address q,inferInstance,address_infinite (by omega),Address.tree q,Address.neighbor,
    Address.root,fun k => Address.project (a k),Address.isTree q,
    ⟨Address.neighbor_adj,Address.neighbor_injective,Address.neighbor_onto⟩,Address.regular,
    fun k => Address.project_cover (hp k) (a k),fun _ _ => rfl⟩

theorem regular_compact (hd : 3 ≤ d) (hne : ¬BadLimit d) (hr : Rigid61 d κ A)
    (hs : Scale d s) (hb : Turn d s b) :
    RegularCompact d (fun _ _ z => Window d κ b z)
      (fun m F => A m F ∧ (DegreeLE F d → Lower F (WeakSpectral.cost d))) := by
  intro n G v hn hn' hreg hg hh hbad hv
  obtain ⟨V,hV,hI,T,N,o,π,ht,hN,hrg,hπ,ho⟩ := tree_for_hosts hd hreg
  letI := hV
  letI := hI
  have hdeg (i) : DegreeLE (G i) d := fun j => (hreg i j).le
  have hu := root_uniform ho
  have hp := root_probability hn
  have hG := hg.mono fun i hi => hi.2 (hdeg i)
  rcases compact_or_markov hd hn hn' hdeg ht hN hu hp hπ hbad hh hG hr
    (hg.mono fun _ hi => hi.1) hrg hs hb hv with h|⟨B,y,ν,hw,f,R,ψ,hψ,hν⟩
  · exact h
  exact False.elim (hne ⟨V,hV,hI,T,N,o,ν,B,y,ht,hN,hrg,hw.toCounterexample,hw.activity.1,
    hw.activity.2.1,hw.gibbs,hw.markov,n,G,v,π,f,R,ψ,hn,hn',hreg,
    fun i => ⟨(hv i).1,(hv i).2.1⟩,hG,hbad,hπ,ho,hu,hp,hψ,hν⟩)

open Real
theorem fine_rigidity : ∀ᶠ d in atTop,
    WithHighProbabilityDegree d (Field.Fine.Refined.Event d) ∧
      Rigid61 d 0.24 (Field.Fine.Refined.Event d) := by
  filter_upwards [theorem71_proved,large_degree,(Real.tendsto_log_atTop.comp geom_log).eventually
    (eventually_ge_atTop 10)] with d h hd hL
  refine ⟨h.2.2.1,?_⟩
  intro V _ T o ht hreg n G hg σ c ν hν hlim l hlo hG s b hs hb hact
  obtain ⟨a,hc⟩ := critical_exists hd.1 hd.2 hs hb
  have h₁ := (le_add_of_nonneg_right (div_nonneg (by norm_num) hc.pos.le)).trans (hc.tight hL)
  have h₂ := hact.trans (exp_le_exp.mpr
    ((sub_le_self _ (rpow_nonneg (Nat.cast_nonneg _) _)).trans h₁))
  have hp : 0 < l := lt_of_lt_of_le (by have := hd.1; positivity) hlo
  exact (h.2.2.2 V T o ht hreg n G hg σ c ν hν hlim l hlo hG h₂ s hs).2 b hb
    ((log_le_iff_le_exp hp).mpr hact)

end
end Transition.Table
#print axioms Transition.Table.regular_compact
#print axioms Transition.Table.fine_rigidity
