import Transition.GeometryVacancyFineNearLowMarkov
import Transition.SmallActivityBridgeMarginal
import Transition.SmallActivityBridgeViolation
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
variable {T : SimpleGraph V}

section
attribute [local instance high] Small.stateFintype
theorem fixed_low_markov [Countable V] [Infinite V] (hn : ∀ i, 0 < n i)
    (hn' : Tendsto n atTop atTop) (hd : ∀ i, DegreeLE (G i) d) (hT : T.IsTree)
    (hN : TreePorts T N) (π : ∀ i, Fin (n i) → V → Fin (n i))
    (hπ : ∀ i j, Covers N (G i) (π i j)) (ho : ∀ i j, π i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hv : ∀ i, 0 < v i) (hl : Tendsto v atTop (𝓝 l))
    (hR : ∀ i, normSq (law (G i) (v i)) (R i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => v i) (R i) / (n i:ℝ)) atTop (𝓝 0))
    {κ s : ℝ} {A : ∀ m, Graph m → Prop}
    (hr : Profile62 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)
    (hs : Scale d s) (hd' : 0 < d) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hlo : 1 ≤ l) (hhi : l ≤ 1.05) (hlow : ∀ i, Low d (R i)) :
    ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧ TreeGibbs T μ l ∧
      TreeMarkovLaw T d μ l ∧ FixedLaw n G v R N o μ := by
  have h (P : ∀ i, Fin (n i) → V → Fin (n i)) (hP : ∀ i j, Covers N (G i) (P i j))
      (hO : ∀ i j, P i j o = j) :=
    low_markov hn hn' G hd hT hN P hP hO hbad
      (fun i X => fixedCover (hn i) (hP i) (hO i) X)
      (fun i _ w => (congrArg (P i) (hO i w)).symm) hv hl R hR he hr hg ht hs hd' hk hlo hhi hlow
  obtain ⟨μ,hμ,hgibbs,hm⟩ := (h π hπ ho).exists hR
  letI := hμ
  refine ⟨μ,hμ,hgibbs,hm,?_⟩
  intro P hP hO f hf hf'
  have h' := h P hP hO
  obtain ⟨η,hη,_,hm'⟩ := h'.exists hR
  letI := hη
  have hl' := ge_of_tendsto hl (Eventually.of_forall fun i => (hv i).le)
  rw [TreeLaw.unique hT hl' hm hm']
  refine mean_of_inTilt hv hR ?_ ?_ (h'.concentrate hT hl' hv hm' _ _ ?_)
  case refine_3 =>
    intro φ hφ X ha
    have hh := ha.weak hN f hf hf'
    refine hh.congr fun k => ?_
    exact fixed_avg (hn (φ k)) (hP (φ k)) (hO (φ k)) (X k) f
  · intro i X
    have hp : 0 < (n i:ℝ) := Nat.cast_pos.mpr (hn i)
    refine ⟨div_nonneg (sum_nonneg fun _ _ => (hf' _).1) hp.le,(div_le_one hp).mpr ?_⟩
    exact (sum_le_sum (fun _ _ => (hf' _).2)).trans (by simp)
  have hi := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ:=η)
  exact ⟨integral_nonneg fun _ => (hf' _).1,(integral_mono hi (integrable_const 1)
    (fun x => (hf' x).2)).trans (by simp)⟩
end
theorem DrawLimit.low_markov [Countable V] [Infinite V] [IsProbabilityMeasure ν]
    (h : DrawLimit G v g R p π id ν)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hd : ∀ i, DegreeLE (G i) d) (hT : T.IsTree)
    (hN : TreePorts T N) (hu : ∀ i, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hv : ∀ i, 0 < v i) (hl : Tendsto v atTop (𝓝 l))
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => v i) (R i) / (n i:ℝ)) atTop (𝓝 0))
    {κ s : ℝ} {A : ∀ m, Graph m → Prop}
    (hr : Profile62 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)
    (hs : Scale d s) (hd' : 0 < d) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hlo : 1 ≤ l) (hhi : l ≤ 1.05) (hlow : ∀ i, Low d (R i)) :
    TreeGibbs T (ν.map spins) l ∧ TreeMarkovLaw T d (ν.map spins) l := by
  choose q hq using fun i j => (hu i).fiber (hn i) j
  have hR' := hR
  have he' := he
  simp_rw [Small.stateFintype_eq] at hR' he'
  obtain ⟨μ,hμ,hgibbs,hm,hfix⟩ := fixed_low_markov (G:=G) (v:=v) (R:=R) (o:=o)
    hn hn' hd hT hN (fun i j => π i (q i j)) (fun i j => hπ i _)
    (fun i j => (mem_filter.mp (hq i j)).2) hbad hv hl hR' he' hr hg ht hs hd' hk hlo hhi hlow
  letI := hμ
  rw [h.spins_eq hn hu hp hπ hfix]
  exact ⟨hgibbs,hm⟩
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.low_markov

