import Transition.SmallActivityBridgeTwigTotal
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

variable [Countable V] [IsProbabilityMeasure ν]

theorem twig_limit (hs : TreeShape a) (ht : Summable (toll T N ν l v)) (i : Fin d) :
    Tendsto (fun k => twigBill T a ν l k v i) atTop (𝓝 (bill T a ν l v i)) := by
  let F (k : ℕ) := (↑(twigs a k v i) : Set V).indicator (toll T N ν l v)
  have he (k : ℕ) : twigBill T a ν l k v i = ∑' z, F k z := by
    rw [twigBill,← Finset.tsum_subtype (twigs a k v i)]
    exact _root_.tsum_subtype (↑(twigs a k v i) : Set V) (toll T N ν l v)
  simp_rw [he,bill]
  rw [_root_.tsum_subtype]
  refine tendsto_tsum_of_dominated_convergence (f:=F) ht ?_ ?_
  · intro z
    apply tendsto_const_nhds.congr'
    by_cases h : z ∈ Frond a v i
    · obtain ⟨k,hk⟩ := (twigs_iff hs).mp h
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (Set.indicator_of_mem h _).trans
        (Set.indicator_of_mem (show z ∈ (↑(twigs a n v i) : Set V) from twigs_mono a _ _ hn hk) _).symm
    filter_upwards with k
    rw [Set.indicator_of_not_mem h]
    exact (Set.indicator_of_not_mem (mt (fun hz => twigs_sub hs k v i (a:=a) (show z ∈ _ from hz)) h) _).symm
  filter_upwards with k z
  unfold F
  by_cases hz : z ∈ (↑(twigs a k v i) : Set V)
  · rw [Set.indicator_of_mem hz,Real.norm_of_nonneg (toll_nn _ _ _ _ _ _)]
  rw [Set.indicator_of_not_mem hz,norm_zero]
  exact toll_nn _ _ _ _ _ _

theorem Balanced.bill_eq (h : Balanced N v ν) (hb : ∀ᵐ t ∂ν, Bounded B t)
    (hT : T.Connected) (hN : TreePorts T N) (hs : TreeShape a)
    (ht : Summable (toll T N ν l v))
    (r : Fin d → Fin d) (hr : ∀ j, N (N v j) (r j) = v) :
    (∑ j, bill T a ν l v j) = (∑ j, bill T a ν l (N v j) (r j)) ∧
    (∑ j, bill T a ν l v j) ≤ ∑' z, toll T N ν l v z := by
  have h₁ := tendsto_finset_sum univ (fun j _ => twig_limit hs ht j)
  have h₂ := tendsto_finset_sum univ (fun j _ =>
    twig_limit hs (h.summable hb hT hN hs ht j) (r j))
  exact ⟨tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    (Eventually.of_forall fun k => h.twigs hb hs hN l k r hr),
    le_of_tendsto h₁ (Eventually.of_forall (twig_upper hs ht))⟩

theorem Balanced.square (h : Balanced N v ν) (hb : ∀ᵐ t ∂ν, Bounded B t) :
    (∑ j, ∫ t, (mark (N v j) t)^2 ∂ν) = (d:ℝ) * ∫ t, (mark v t)^2 ∂ν := by
  have ht : ScalarTest N (fun u t => (mark u t)^2) := by
    refine ⟨fun u => ((mark_scalar N).1 u).pow 2,?_⟩
    intro n G g R W _ π hπ
    obtain ⟨Y,hY⟩ := (mark_scalar N).2 G g R π hπ
    exact ⟨fun X u => (Y X u)^2,fun s u => congrArg (·^2) (hY s u)⟩
  have hh := h.scalar ht
  rw [integral_finset_sum _ (fun _ _ => (mark_mem hb v).integrable_sq),
    integral_finset_sum _ (fun j _ => (mark_mem hb (N v j)).integrable_sq)] at hh
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh.symm

theorem LimitData.toll_bound {C : ℝ} {y : ℕ → ℝ} (h : LimitData T N v ν C B y) :
    ∑' z, toll T N ν (y 0) v z ≤ Bridge.energySup y := by
  have ht : Summable (fun z => ∫ x, ‖remoteCost T N v (y 0) z x‖ ∂ν) := by
    simp only [Real.norm_of_nonneg (remote_nn _ _ _ _ _ _)]
    exact h.summable
  have he := hasSum_integral_of_summable_integral_norm
    (integrable_remote h.bounded T N v (y 0)) ht
  exact he.tsum_eq.trans_le h.energy
end
end Transition.Table
#print axioms Transition.Table.Balanced.bill_eq
#print axioms Transition.Table.LimitData.toll_bound
