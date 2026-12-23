import Transition.SmallActivityBridgeFixed
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}
attribute [local instance high] Small.stateFintype
variable {T : SimpleGraph V} {μ : Measure (V → Bool)}

theorem mean_of_inTilt (hv : ∀ i, 0 < v i)
    (hR : ∀ i, normSq (law (G i) (v i)) (R i) = 1)
    {F : ∀ i, State (G i) → ℝ} {a : ℝ}
    (hF : ∀ i X, 0 ≤ F i X ∧ F i X ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (h : InTiltProbability G v R F a) :
    Tendsto (fun i => mean (tilted (G i) (fun _ => v i) (R i)) (F i)) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht := h (ε/2) (half_pos he)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with i hi
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (tilt_abs_le (hv i) (hR i) ha (half_pos he).le (F i) (hF i))
    (by linarith only [hi])

def FixedLaw (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ) (R : ∀ i, State (G i) → ℝ)
    (N : V → Fin d → V) (o : V) (μ : Measure (V → Bool)) :=
  ∀ (π : ∀ i, Fin (n i) → V → Fin (n i)), (∀ i j, Covers N (G i) (π i j)) →
    (∀ i j, π i j o = j) → ∀ f : (V → Bool) → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    Tendsto (fun i => mean (tilted (G i) (fun _ => v i) (R i)) (fixedAvg (π i) f))
      atTop (𝓝 (∫ x, f x ∂μ))

theorem fixed_markov [Countable V] [Infinite V] (hn : ∀ i, 0 < n i)
    (hn' : Tendsto n atTop atTop) (hd : ∀ i, DegreeLE (G i) d) (hT : T.IsTree)
    (hN : TreePorts T N) (π : ∀ i, Fin (n i) → V → Fin (n i))
    (hπ : ∀ i j, Covers N (G i) (π i j)) (ho : ∀ i j, π i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hv : ∀ i, 0 < v i) (hl : Tendsto v atTop (𝓝 l))
    (hR : ∀ i, normSq (law (G i) (v i)) (R i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => v i) (R i) / (n i:ℝ)) atTop (𝓝 0))
    {κ s b : ℝ} {A : ∀ m, Graph m → Prop}
    (hr : Rigid61 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)
    (hs : Scale d s) (hb : Turn d s b)
    (hlo : 1/(2*(d:ℝ)) ≤ l) (hhi : l ≤ Real.exp (b-(d:ℝ)^(-κ))) :
    ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧ TreeGibbs T μ l ∧
      TreeMarkovLaw T d μ l ∧ FixedLaw n G v R N o μ := by
  have h (P : ∀ i, Fin (n i) → V → Fin (n i)) (hP : ∀ i j, Covers N (G i) (P i j))
      (hO : ∀ i j, P i j o = j) :=
    tilted_empirical_markov hn hn' G hd hT hN P hP hO hbad
      (fun i X => fixedCover (hn i) (hP i) (hO i) X)
      (fun i _ w => (congrArg (P i) (hO i w)).symm) hv hl R hR he hr hg ht hs hb hlo hhi
  obtain ⟨μ,hμ,hgibbs,hm,_⟩ := h π hπ ho
  letI := hμ
  refine ⟨μ,hμ,hgibbs,hm,?_⟩
  intro P hP hO f hf hf'
  obtain ⟨η,hη,_,hm',_,h'⟩ := h P hP hO
  letI := hη
  have hl' := ge_of_tendsto hl (Eventually.of_forall fun i => (hv i).le)
  rw [TreeLaw.unique hT hl' hm hm']
  have hh := h' f hf hf'
  simp_rw [fixed_avg] at hh
  refine mean_of_inTilt hv hR ?_ ?_ hh
  · intro i X
    have hp : 0 < (n i:ℝ) := Nat.cast_pos.mpr (hn i)
    refine ⟨div_nonneg (sum_nonneg fun _ _ => (hf' _).1) hp.le,(div_le_one hp).mpr ?_⟩
    exact (sum_le_sum (fun _ _ => (hf' _).2)).trans (by simp)
  have hi := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ:=η)
  exact ⟨integral_nonneg fun _ => (hf' _).1,(integral_mono hi (integrable_const 1)
    (fun x => (hf' x).2)).trans (by simp)⟩
end
end Transition.Table
#print axioms Transition.Table.fixed_markov