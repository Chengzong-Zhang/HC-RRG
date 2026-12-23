import Transition.SmallActivityBridgeTwigs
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

def twigFee (T : SimpleGraph V) (a : Forward N) (l : ℝ) (k : ℕ) (v : V)
    (i : Fin d) (x : Record V) :=
  ∑ z ∈ twigs a k v i, remoteCost T N v l z x

def twigBill (T : SimpleGraph V) (a : Forward N) (ν : Measure (Record V)) (l : ℝ)
    (k : ℕ) (v : V) (i : Fin d) := ∑ z ∈ twigs a k v i, toll T N ν l v z

theorem twig_test (hs : TreeShape a) (hN : TreePorts T N) (l : ℝ) (k : ℕ) :
    SplitTest N (twigFee T a l k) := by
  constructor
  · intro v i
    refine continuous_finset_sum _ fun z _ => ?_
    unfold remoteCost
    by_cases he : v ≠ z ∧ ¬ T.Adj v z
    · simp only [if_pos he]
      exact (continuous_const.mul (free_continuous N v)).mul
        ((free_continuous N z).mul (by fun_prop))
    simp only [if_neg he]
    exact continuous_const
  intro n G g R W _ π hπ
  let f := fun X u z => l^2 * (if Available G X u then 1 else 0) *
    ((if Available G X z then 1 else 0) * (Spread.z G g R u (toggle G X z) - Spread.z G g R u X)^2)
  refine ⟨fun X u w => ∑ z ∈ univ.filter (fun z => G.Adj w z ∧ z ≠ u), walkSum G (f X u) k w z,?_⟩
  intro s v i
  let ρ := π s.2
  let F := f s.1 (ρ v)
  have hh (z) (hz : z ∈ twigs a k v i) : remoteCost T N v l z (draw G g R π s) = F (ρ z) := by
    have hf := frond_far hs (twigs_sub hs k v i hz)
    have hr : v ≠ z ∧ ¬ T.Adj v z := by
      refine ⟨hf.1.symm,fun hh => ?_⟩
      obtain ⟨j,hj⟩ := hN.complete _ _ hh
      exact hf.2 j hj.symm
    rw [remoteCost,if_pos hr,draw,changeCost,freeIndicator,freeIndicator,
      legal_record G (hπ s.2),legal_record G (hπ s.2)]
    rfl
  rw [twigFee,sum_congr rfl hh,twigs,sum_biUnion (hs.child v i k).2]
  refine Eq.trans (sum_congr rfl (fun j _ => sites_sum (hπ s.2) hs (N v i) (a.next v i j) F k)) ?_
  exact cover_forward (hπ s.2) a v i (walkSum G F k (ρ (N v i)))

variable [Countable V] [IsProbabilityMeasure ν]

theorem twig_integral (hb : ∀ᵐ t ∂ν, Bounded B t) (T : SimpleGraph V) (a : Forward N)
    (l : ℝ) (k : ℕ) (v : V) (i : Fin d) :
    Integrable (twigFee T a l k v i) ν ∧
    (∫ t, twigFee T a l k v i t ∂ν) = twigBill T a ν l k v i :=
  ⟨integrable_finset_sum _ (fun z _ => integrable_remote hb T N v l z),
    integral_finset_sum _ (fun z _ => integrable_remote hb T N v l z)⟩

theorem Balanced.twigs (h : Balanced N v ν) (hb : ∀ᵐ t ∂ν, Bounded B t) (hs : TreeShape a)
    (hN : TreePorts T N) (l : ℝ) (k : ℕ)
    (r : Fin d → Fin d) (hr : ∀ j, N (N v j) (r j) = v) :
    (∑ j, twigBill T a ν l k v j) = ∑ j, twigBill T a ν l k (N v j) (r j) := by
  have hh := h.split hN.inj (twig_test hs hN l k) r hr a
  rw [integral_finset_sum _ (fun j _ => (twig_integral hb T a l k v j).1),
      integral_finset_sum _ (fun j _ => (twig_integral hb T a l k (N v j) (r j)).1)] at hh
  simpa only [(twig_integral hb T a l k _ _).2] using hh

theorem Balanced.scalar (h : Balanced N v ν) {f' : V → Record V → ℝ} (hf : ScalarTest N f') :
    (∫ t, ∑ _j : Fin d, f' v t ∂ν) = ∫ t, ∑ j, f' (N v j) t ∂ν := by
  have he : EdgeTest N (fun i _ => f' i) := by
    refine ⟨fun i _ => hf.1 i,?_⟩
    intro n G g R W _ π hπ
    obtain ⟨Y,hY⟩ := hf.2 G g R π hπ
    exact ⟨fun X u _ => Y X u,fun s i _ _ => hY s i⟩
  exact h _ he
end
end Transition.Table
#print axioms Transition.Table.Balanced.twigs
