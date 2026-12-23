import Transition.TreeLeafGeneralVariance

namespace Transition.Local
open Classical P8Hardcore Finset
noncomputable section
set_option maxHeartbeats 900000

variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)
  (i j : V) {S : Finset V}

theorem siteVariance_nonneg (k : V) (hu : ∀ k, 0 ≤ u k) (f : State G → ℝ) (X : State G) :
    0 ≤ siteVariance G u k f X := by
  unfold siteVariance
  split
  · have h := hu k
    positivity
  · exact le_rfl

theorem average_site_nonneg (k : V) (hu : ∀ k, 0 ≤ u k) (f : State G → ℝ) (X : State G) :
    0 ≤ leafAverage G u i (siteVariance G u k f) X := by
  unfold leafAverage
  split
  · rename_i hi
    have h := hu i
    have h₁ := siteVariance_nonneg G u k hu f X
    have h₂ := siteVariance_nonneg G u k hu f (insertState G X i hi)
    positivity
  · exact siteVariance_nonneg G u k hu f X

private theorem two_value_jensen {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    ((x+a*y)/(1+a))^2 ≤ (x^2+a*y^2)/(1+a) := by
  have h : 0 < 1+a := by linarith
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos h) h).mpr
  nlinarith only [mul_nonneg (by positivity : 0 ≤ a*(1+a)) (sq_nonneg (x-y))]

theorem leaf_other_site (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    {k : V} (hki : k ≠ i) (hkj : k ≠ j) (f : State G → ℝ) :
    mean (hardCore G (prune u i j)) (siteVariance G (prune u i j) k (leafAverage G u i f)) ≤
      mean (hardCore G u) (siteVariance G u k f) := by
  rw [leaf_expected_value G u i j hl hu hs (siteVariance G u k f)]
  unfold mean
  refine sum_le_sum fun X _ => ?_
  by_cases hX : X.val ⊆ S.erase i
  swap
  · have hp : Supported (prune u i j) (S.erase i) := prune_supported u i j hs
    simp [hardCore,weight_out G _ hp X hX]
  apply mul_le_mul_of_nonneg_left _ ((hc_prob G _ (prune_nonneg u i j hu)).1 X)
  have huk : prune u i j k = u k := by simp [prune,hki,hkj]
  by_cases hkS : k ∈ S
  swap
  · have hz := hs k hkS
    simp only [siteVariance,huk,hz,zero_div,zero_mul,dite_eq_ite,ite_self]
    exact average_site_nonneg G u i k hu f X
  by_cases hk : Available G X k
  swap
  · rw [siteVariance,dif_neg hk]
    exact average_site_nonneg G u i k hu f X
  let Y := insertState G X k hk
  have hXS : X.val ⊆ S := hX.trans (erase_subset _ _)
  have hi₀ : i ∉ X.val := fun hi => (mem_erase.mp (hX hi)).1 rfl
  have hjY : j ∈ Y.val ↔ j ∈ X.val := by simp [Y,insertState,Ne.symm hkj]
  have hiY : i ∉ Y.val := by simp [Y,insertState,Ne.symm hki,hi₀]
  have hYS : Y.val ⊆ S := insert_subset hkS hXS
  have hni : ¬ G.Adj i k := fun h => hkj (hl.2.2 k hkS h)
  have hk₀ : 0 ≤ u k/(1+u k) := by have h := hu k; positivity
  by_cases hi : Available G X i
  · have hi' : Available G Y i :=
      (available_insert_iff G X k i hk).mpr ⟨Ne.symm hki,hni,hi⟩
    have hk' : Available G (insertState G X i hi) k :=
      (available_insert_iff G X i k hi).mpr ⟨hki,fun h => hni h.symm,hk⟩
    have hex : insertState G Y i hi' = insertState G (insertState G X i hi) k hk' :=
      Subtype.ext (Finset.insert_comm _ _ _)
    have ha := hu i
    have hden : 0 < 1+u i := by linarith
    have hYok : Available G (insertState G X k hk) i := hi'
    have heX : insertState G (insertState G X k hk) i hYok =
        insertState G (insertState G X i hi) k hk' := hex
    simp only [siteVariance,leafAverage,huk,dif_pos hk,dif_pos hi,dif_pos hYok,dif_pos hk',heX]
    have hdif : (f Y+u i*f (insertState G (insertState G X i hi) k hk'))/(1+u i) -
        (f X+u i*f (insertState G X i hi))/(1+u i) =
        ((f Y-f X)+u i*(f (insertState G (insertState G X i hi) k hk')-f (insertState G X i hi)))/(1+u i) := by ring
    rw [hdif]
    exact (mul_le_mul_of_nonneg_left (two_value_jensen ha _ _) hk₀).trans_eq (by ring)
  · have hjX : j ∈ X.val :=
      Classical.byContradiction (fun hn => hi ((leaf_available G i j hl X hi₀ hXS).mpr hn))
    have hi' : ¬ Available G Y i :=
      mt (leaf_available G i j hl Y hiY hYS).mp (not_not.mpr (hjY.mpr hjX))
    have hYok : ¬ Available G (insertState G X k hk) i := hi'
    simp only [siteVariance,leafAverage,huk,dif_pos hk,dif_neg hi,dif_neg hYok,le_refl]

end
end Transition.Local

#print axioms Transition.Local.leaf_other_site
