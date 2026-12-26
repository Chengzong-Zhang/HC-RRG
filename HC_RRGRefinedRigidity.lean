import HC_RRGCoarseRigidity
import HC_RRGEventTransport
import Transition.GeometryVacancyFineNearTheorem
import Transition.GeometryVacancyFineHitLemma

namespace HC_RRG
open Classical Filter Finset MeasureTheory Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

/-- The common exterior-mass witness and the refined rigidity conclusion
on the same empirical Gibbs limit. -/
def RefinedExterior (d : ℕ) (C : ℝ) {V : Type} (T : SimpleGraph V) (o : V)
    (ν : Measure (V → Bool)) (activity : ℝ) : Prop :=
  activity ≤ Real.exp (5*Real.log (Real.log d)/Real.log d) →
  ∀ s : ℝ, Scale d s →
    let b := Real.log activity
    (¬ Native6.homogeneous T d ν activity →
      ∃ M : ℝ, 0 < M ∧ M ≤ 0.04 ∧ slope d s M b ≤ C*(d:ℝ)^(-0.241:ℝ) ∧
        |d*ν.real {x | x o = true} - (Real.log d+b-Real.log M)| ≤ C*(d:ℝ)^(-0.242:ℝ)) ∧
    (∀ bstar : ℝ, Turn d s bstar → b ≤ bstar-(d:ℝ)^(-0.24:ℝ) → Native6.homogeneous T d ν activity)

/-- Revised D.1. The event is uniform in activity and the empirical sequence. -/
theorem refinedRigidity :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∃ E : ∀ n, Graph n → Prop, Native11.graphEvent d E ∧
        GibbsLimitsHave d E (fun T o ν activity => RefinedExterior d C T o ν activity) := by
  obtain ⟨C,hC,D,hD⟩ := theorem71_semantic_proved
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop D] with d hd
  obtain ⟨hdpos,_,hturn,E,hE,h⟩ := hD d hd
  refine ⟨E,hE,?_⟩
  intro V inst T o htree hreg n G hG spins cover ν hν hlim activity hlo hg hhi s hs
  obtain ⟨bstar,hbstar,_⟩ := hturn s hs
  have hpos : 0 < activity := (show (0:ℝ) < 1/(2*(d:ℝ)) by positivity).trans_le hlo
  have hlocal (b : ℝ) (hb : Turn d s b) :=
    h V T o htree hreg n G hG spins cover ν hν hlim (Real.log activity) s b
      (by rwa [Real.exp_log hpos]) (by rwa [Real.exp_log hpos])
      (by rwa [Real.exp_log hpos]) hs hb
  refine ⟨?_,?_⟩
  · intro hne
    have hmarkov : ¬ TreeMarkovLaw T d ν (Real.exp (Real.log activity)) := by
      rw [Real.exp_log hpos]
      exact fun hh => hne (Native6.homogeneous_iff.mpr hh)
    exact (hlocal bstar hbstar).1 hmarkov
  · intro b hb hbelow
    apply Native6.homogeneous_iff.mpr
    rw [← Real.exp_log hpos]
    exact (hlocal b hb).2 hbelow

/-- Revised D.2 on a single graph. The first bound applies to all sets of
the indicated sizes, independently of the weight function and heavy set. -/
def CriticalHitEvent (d n : ℕ) (G : Graph n) : Prop :=
  let l := Real.log d
  let deg (Y : Finset (Fin n)) (i : Fin n) := ((Y.filter (G.Adj i)).card:ℝ)
  (∀ T : Finset (Fin n), 1.9992*l ≤ d*(T.card:ℝ)/n → d*(T.card:ℝ)/n ≤ 3*l →
    ((univ.filter fun i => i ∉ T ∧ deg T i < 0.36*l).card:ℝ) ≤ l^4*n/d) ∧
  ∀ (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 0.5002) →
    ∀ H T : Finset (Fin n), T ⊆ H → (∀ i ∈ T, 0.498 < p i) →
      let ψ (j : Fin n) := if j ∈ H then p j else 0
      let w := d*((∑ j, ψ j)/n)
      (H.card:ℝ) ≤ 2*n*l^4/d → 1.9992*l ≤ d*(T.card:ℝ)/n →
      (1-8*0.0000001)*l ≤ w → w ≤ l+3*Real.log l →
      let R (i : Fin n) := if i ∉ H then ∏ j ∈ univ.filter (G.Adj i), (1-ψ j) else 0
      let R' (i : Fin n) := min (R i) ((d:ℝ)^(-0.247:ℝ))
      |d*((∑ i, R' i)/n)-d*Real.exp (-w)| ≤ (d:ℝ)^(-0.243:ℝ) ∧
      d*((∑ i, (R' i)^2)/n) ≤ (d:ℝ)^(-0.492:ℝ) ∧
      ∀ Y : Finset (Fin n), Y ⊆ H → d*(Y.card:ℝ)/n ≤ 3*l →
        d*Real.exp (-w)*(d*((∑ i ∈ Y, (1-p i))/n))-(d:ℝ)^(-0.243:ℝ) ≤
          d*((∑ i, R' i*min (deg Y i) (20*l))/n)

theorem criticalHit : ∀ᶠ d : ℕ in atTop, Native11.graphEvent d (CriticalHitEvent d) := by
  obtain ⟨D,hD⟩ := lemma72_semantic_proved
  filter_upwards [eventually_ge_atTop D] with d hd
  have he : Native11.graphEvent d (HitSemantic d) := hD d hd
  apply graph_event_eventual_mono he
  filter_upwards [] with n
  intro G _ hg
  refine ⟨hg.1,?_⟩
  intro p hp H T hT hpT ψ w hH ht hwlo hwhi
  exact (hg.2 p hp H T hT hpT hH ht hwlo hwhi).2

end
end HC_RRG

#print axioms HC_RRG.refinedRigidity
#print axioms HC_RRG.criticalHit
