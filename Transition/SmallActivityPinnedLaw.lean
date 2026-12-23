import Transition.SmallActivityLemma91
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G) (u : Fin n → ℝ)

abbrev Residual := G.comap (fun i : ↥(freeSet G B X) => i.val)

def unpin (Y : State (Residual G B X)) : State G := by
  refine ⟨Y.val.map (Function.Embedding.subtype _),(isIndepSet_iff _).mpr ?_⟩
  intro i hi j hj hne hadj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
  exact (isIndepSet_iff _).mp Y.property hk hl (fun h => hne (congrArg Subtype.val h)) hadj

theorem unpin_all (Y : State G) (hY : Y.val ⊆ freeSet G B X) :
    ∃ Z, unpin G B X Z = Y := by
  let A := Y.val.subtype (fun i => i ∈ freeSet G B X)
  have h : (Residual G B X).IsIndepSet (↑A) := by
    apply (isIndepSet_iff _).mpr
    intro i hi j hj hij hadj
    exact (isIndepSet_iff _).mp Y.property (mem_subtype.mp hi) (mem_subtype.mp hj)
      (fun e => hij (Subtype.ext e)) hadj
  exact ⟨⟨A,h⟩,Subtype.ext (subtype_map_of_mem (fun _ hm => hY hm))⟩

theorem unpin_weight (Y : State (Residual G B X)) :
    weight (Residual G B X) (fun i => u i.val) Y =
      weight G (restricted G B X u) (unpin G B X Y) := by
  unfold weight
  change _ = ∏ i ∈ Y.val.map (Function.Embedding.subtype _), restricted G B X u i
  rw [prod_map]
  exact prod_congr rfl fun i _ => (if_pos i.property).symm

theorem unpin_sum (f : State G → ℝ) :
    (∑ Y ∈ @Finset.univ _ (Small.stateFintype (Residual G B X)), weight (Residual G B X) (fun i => u i.val) Y * f (unpin G B X Y)) =
      ∑ Z, weight G (restricted G B X u) Z * f Z := by
  let A := univ.filter (fun Y : State G => Y.val ⊆ freeSet G B X)
  have hs : Supported (restricted G B X u) (freeSet G B X) := fun _ h => if_neg h
  conv_rhs =>
    rw [← sum_subset (subset_univ A) (fun Z hZ hn => by
      have hno : ¬ Z.val ⊆ freeSet G B X := fun he => hn (mem_filter.mpr ⟨hZ,he⟩)
      rw [weight_out G _ hs Z hno,zero_mul])]
  apply sum_bij (fun Y _ => unpin G B X Y)
  · intro Y _
    exact mem_filter.mpr ⟨mem_univ _,fun _ h => property_of_mem_map_subtype Y.val h⟩
  · intro Y _ Z _ e
    apply Subtype.ext
    have h : Y.val.map (Function.Embedding.subtype _) = Z.val.map (Function.Embedding.subtype _) :=
      congrArg Subtype.val e
    exact (Finset.map_injective _) h
  · intro Y hY
    obtain ⟨Z,e⟩ := unpin_all G B X Y (mem_filter.mp hY).2
    exact ⟨Z,@Finset.mem_univ _ (Small.stateFintype (Residual G B X)) _,e⟩
  · intro Y _
    rw [unpin_weight]

/-- The exterior of B is pinned to its values in X. Only vertices in B
not forced vacant by an exterior occupied neighbor remain. The distribution
of the occupied interior set is exactly the Gibbs law of this induced graph. -/
theorem pinned_law (hu : ∀ k, 0 < u k) (f : State G → ℝ) :
    mean (fiberK G (hardCore G u) B X) (fun Y => f (freePart G B Y)) =
      @mean _ (Small.stateFintype (Residual G B X)) (hardCore (Residual G B X) (fun i => u i.val)) (fun Z => f (unpin G B X Z)) := by
  rw [mean_restricted G B X u hu _ f (fun _ _ => rfl)]
  have hh := unpin_sum G B X u (fun _ => 1)
  simp only [mul_one,partition_fin] at hh
  change partition (Residual G B X) (fun i => u i.val) = _ at hh
  simp only [mean,hardCore,div_mul_eq_mul_div,← sum_div,unpin_sum,hh]

end
end Transition.Local
#print axioms Transition.Local.pinned_law
