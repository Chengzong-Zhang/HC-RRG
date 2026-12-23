import Transition.SmallActivityBridgeTwigFee
import Transition.SmallActivityBridgeResidual
import Mathlib.Analysis.Normed.Group.Tannery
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

theorem twig_nn (T : SimpleGraph V) (a : Forward N) (ν : Measure (Record V))
    (l : ℝ) (k : ℕ) (v : V) (i : Fin d) :
    0 ≤ twigBill T a ν l k v i := sum_nonneg fun _ _ => toll_nn _ _ _ _ _ _

theorem twigs_disjoint (hs : TreeShape a) (v : V) (k : ℕ) :
    (univ : Finset (Fin d)).toSet.PairwiseDisjoint (twigs a k v) := by
  intro i _ j _ h
  exact disjoint_left.mpr fun z hz hz' => Set.disjoint_left.mp (side_disjoint hs v h)
    (twigs_sub hs k v i hz).1 (twigs_sub hs k v j hz').1

theorem twig_upper (hs : TreeShape a) (ht : Summable (toll T N ν l v)) (k : ℕ) :
    (∑ j, twigBill T a ν l k v j) ≤ ∑' z, toll T N ν l v z := by
  unfold twigBill
  rw [← sum_biUnion (twigs_disjoint hs v k)]
  exact ht.sum_le_tsum _ (fun _ _ => toll_nn _ _ _ _ _ _)

theorem in_twigs (hT : T.Connected) (hN : TreePorts T N) (hs : TreeShape a)
    {z : V} (hz : v ≠ z ∧ ¬ T.Adj v z) : ∃ k i, z ∈ twigs a k v i := by
  obtain ⟨p⟩ := hT v z
  have hh := (radius_path hN p.length v z).mpr ⟨p,le_rfl⟩
  rw [hs.ball,mem_insert] at hh
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hh.resolve_left hz.1.symm)
  obtain ⟨k,hk⟩ := (twigs_iff hs (i:=i) (v:=v) (z:=z)).mp ⟨⟨_,hi⟩,fun he =>
    hz.2 ((show z = N v i from he).symm ▸ hN.adj v i)⟩
  exact ⟨k,i,hk⟩

theorem summable_twigs (hT : T.Connected) (hN : TreePorts T N) (hs : TreeShape a)
    {C : ℝ} (hC : ∀ k, (∑ i, twigBill T a ν l k v i) ≤ C) :
    Summable (toll T N ν l v) := by
  refine summable_of_sum_le (fun _ => toll_nn _ _ _ _ _ _) (c:=C) ?_
  intro S
  let R := S.filter fun z => v ≠ z ∧ ¬ T.Adj v z
  have he : ∑ z ∈ S, toll T N ν l v z = ∑ z ∈ R, toll T N ν l v z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hz'
    have hh : ¬(v ≠ z ∧ ¬ T.Adj v z) := fun h => hz' (mem_filter.mpr ⟨hz,h⟩)
    simp [toll,remoteCost,hh]
  have he' (z) (hz : z ∈ R) : ∀ᶠ k in atTop, z ∈ univ.biUnion (twigs a k v) := by
    obtain ⟨k,i,hk⟩ := in_twigs hT hN hs (mem_filter.mp hz).2
    filter_upwards [eventually_ge_atTop k] with n hn
    exact mem_biUnion.mpr ⟨i,mem_univ _,twigs_mono a _ _ hn hk⟩
  obtain ⟨k,hk⟩ := (eventually_all_finset R).mpr he' |>.exists
  have hh := hC k
  unfold twigBill at hh
  rw [← sum_biUnion (twigs_disjoint hs v k)] at hh
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg (fun z hz => hk z hz)
    (fun _ _ _ => toll_nn _ _ _ _ _ _)).trans hh

theorem split_total {F : V → Fin d → Record V → ℝ} (h : SplitTest N F) :
    ScalarTest N (fun v t => ∑ i, F v i t) := by
  refine ⟨fun v => continuous_finset_sum _ (fun i _ => h.1 v i),?_⟩
  intro n G g R W _ π hπ
  obtain ⟨Y,hY⟩ := h.2 G g R π hπ
  refine ⟨fun X u => rateAdj G (Y X u) u,?_⟩
  intro s v
  simp_rw [hY]
  exact (hπ s.2).sum v _

theorem twig_total_integral (hb : ∀ᵐ t ∂ν, Bounded B t) (T : SimpleGraph V) (a : Forward N)
    (l : ℝ) (k : ℕ) (v : V) :
    Integrable (fun t => ∑ i, twigFee T a l k v i t) ν ∧
    (∫ t, ∑ i, twigFee T a l k v i t ∂ν) = ∑ i, twigBill T a ν l k v i := by
  have hi := fun j (_ : j ∈ univ) => (twig_integral hb T a l k v j).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  exact sum_congr rfl fun j _ => (twig_integral hb T a l k v j).2

theorem Balanced.summable (h : Balanced N v ν) (hb : ∀ᵐ t ∂ν, Bounded B t)
    (hT : T.Connected) (hN : TreePorts T N) (hs : TreeShape a)
    (ht : Summable (toll T N ν l v)) (i : Fin d) : Summable (toll T N ν l (N v i)) := by
  refine summable_twigs (a:=a) hT hN hs (C:=(d:ℝ) * ∑' z, toll T N ν l v z) ?_
  intro k
  have hh := h.scalar (split_total (twig_test hs hN l k))
  rw [integral_finset_sum _ (fun _ _ => (twig_total_integral hb T a l k v).1),
    integral_finset_sum _ (fun j _ => (twig_total_integral hb T a l k (N v j)).1)] at hh
  simp only [(twig_total_integral hb T a l k _).2,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hh
  exact le_trans (single_le_sum (f:=fun j => ∑ b, twigBill T a ν l k (N v j) b)
    (fun _ _ => sum_nonneg fun _ _ => twig_nn _ _ _ _ _ _ _) (mem_univ i))
    (hh.ge.trans (mul_le_mul_of_nonneg_left (twig_upper hs ht k) (by positivity)))

end
end Transition.Table
#print axioms Transition.Table.Balanced.summable
