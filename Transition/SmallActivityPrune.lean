import Transition.SmallActivityLeaf
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (i j : V)
  {S : Finset V}

def prune (k : V) : ℝ := if k = i then 0 else if k = j then u k / (1+u i) else u k

def Supported (S : Finset V) : Prop := ∀ k, k ∉ S → u k = 0

omit [Fintype V] in
theorem prune_supported (hs : Supported u S) : Supported (prune u i j) (S.erase i) := by
  intro k hk
  by_cases he : k = i
  · simp [prune,he]
  · have h : k ∉ S := fun hh => hk (mem_erase.mpr ⟨he,hh⟩)
    simp [prune,he,hs k h]

omit [Fintype V] in
theorem prune_nonneg (hu : ∀ k, 0 ≤ u k) (k) : 0 ≤ prune u i j k := by
  have hi := hu i
  have hk := hu k
  unfold prune
  split_ifs <;> positivity

omit [Fintype V] in
theorem weight_out (hs : Supported u S) (X : State G) (h : ¬ X.val ⊆ S) : weight G u X = 0 := by
  obtain ⟨k,hk,hk'⟩ := not_subset.mp h
  exact prod_eq_zero hk (hs k hk')

omit [Fintype V] in
theorem prune_weight (hu : ∀ k, 0 ≤ u k) (X : State G) (hi : i ∉ X.val) :
    (1+u i)*weight G (prune u i j) X =
      if j ∈ X.val then weight G u X else (1+u i)*weight G u X := by
  unfold weight
  by_cases hj : j ∈ X.val
  · have hji : j ≠ i := fun e => hi (e ▸ hj)
    have he : (∏ k ∈ X.val.erase j, prune u i j k) = ∏ k ∈ X.val.erase j, u k := by
      apply prod_congr rfl
      intro k hk
      have hk' : k ≠ i := fun e => hi (e ▸ mem_of_mem_erase hk)
      simp [prune,hk',ne_of_mem_erase hk]
    rw [if_pos hj,← mul_prod_erase _ _ hj,← mul_prod_erase _ u hj,he]
    simp only [prune,if_neg hji,if_true]
    rw [← mul_assoc,mul_div_cancel₀ _ (by linarith [hu i] : 1+u i ≠ 0)]
  · rw [if_neg hj]
    congr 1
    apply prod_congr rfl
    intro k hk
    have hki : k ≠ i := fun e => hi (e ▸ hk)
    have hkj : k ≠ j := fun e => hj (e ▸ hk)
    simp [prune,hki,hkj]

omit [Fintype V] in
theorem leaf_available (hl : Leaf G S i j) (X : State G) (hi : i ∉ X.val)
    (hx : X.val ⊆ S) : Available G X i ↔ j ∉ X.val := by
  rw [available_iff_neighbors]
  constructor
  · intro ha hj
    rcases hl.2.1 with rfl|hadj
    · exact hi hj
    · exact ha.2 _ hj hadj
  · exact fun hj => ⟨hi,fun k hk hik => hj ((hl.2.2 k (hx hk) hik) ▸ hk)⟩

theorem erased_sum (F : State G → ℝ) :
    ∑ X, F X = ∑ X ∈ univ.filter (fun X : State G => i ∉ X.val), ∑ Y ∈ siteFiber G i X, F Y := by
  have hm (Y : State G) (_ : Y ∈ univ) :
      eraseState G Y i ∈ univ.filter (fun X : State G => i ∉ X.val) := by simp [eraseState]
  rw [← sum_fiberwise_of_maps_to hm F]
  apply sum_congr rfl
  intro X hX
  simp [siteFiber,eraseState_of_absent G i X (mem_filter.mp hX).2]

theorem raw_site (f : State G → ℝ) :
    raw G u f = baseSum G u i (fun X => f X +
      if h : Available G X i then u i * f (insertState G X i h) else 0) := by
  unfold raw baseSum
  rw [erased_sum G i]
  refine sum_congr rfl fun X hx => ?_
  rw [siteFiber_shape G i X (mem_filter.mp hx).2]
  by_cases hv : Available G X i
  · have hn : X ∉ ({insertState G X i hv} : Finset (State G)) := by
      rw [mem_singleton]
      exact fun h => hv.1 (h.symm ▸ (show i ∈ (insertState G X i hv).val from mem_insert_self _ _))
    simp only [dif_pos hv,sum_insert hn,sum_singleton]
    have he : weight G u (insertState G X i hv) = u i * weight G u X := by
      simp [weight,insertState,prod_insert hv.1]
    rw [he]; ring
  · simp [hv]

theorem leaf_raw (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (f g : State G → ℝ)
    (ha : ∀ X : State G, X.val ⊆ S → ∀ h : Available G X i,
      f X + u i * f (insertState G X i h) = (1+u i) * g X)
    (hb : ∀ X : State G, X.val ⊆ S → i ∉ X.val → j ∈ X.val → f X = g X) :
    raw G u f = (1+u i) * raw G (prune u i j) g := by
  rw [raw_site G u i]
  unfold baseSum raw
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_assoc]
  by_cases hi : i ∈ X.val
  · have hz : weight G (prune u i j) X = 0 :=
      prod_eq_zero hi (by simp [prune] : prune u i j i = 0)
    simp [hi,hz]
  rw [if_pos hi,prune_weight G u i j hu X hi]
  by_cases hx : X.val ⊆ S
  · by_cases hj : j ∈ X.val
    · have h := mt (leaf_available G i j hl X hi hx).mp (not_not.mpr hj)
      simp only [dif_neg h,if_pos hj,add_zero,hb X hx hi hj]
    · have h := (leaf_available G i j hl X hi hx).mpr hj
      simp only [dif_pos h,if_neg hj,ha X hx h]
      ring
  · simp [weight_out G u hs X hx]
end
end Transition.Local
#print axioms Transition.Local.leaf_raw
