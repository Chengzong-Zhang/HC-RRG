import Transition.TreeLeafParentSite

namespace Transition.Local
open Classical P8Hardcore Finset TreeLeafVariance
noncomputable section
set_option maxHeartbeats 1500000

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private theorem cost_monotone {x y c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hxy : x ≤ y) (hy : c*y < 1) :
    rationalCost c K x ≤ rationalCost c K y := by
  have hx' : c*x < 1 := (mul_le_mul_of_nonneg_left hxy hc).trans_lt hy
  unfold rationalCost
  apply (div_le_div_iff₀ (sub_pos.mpr hx') (sub_pos.mpr hy)).mpr
  nlinarith only [mul_nonneg hK (sub_nonneg.mpr hxy),
    mul_nonneg (mul_nonneg hK hc) (sub_nonneg.mpr hxy)]

private theorem siteMean_nonneg (u : V → ℝ) (hu : ∀ k, 0 ≤ u k)
    (f : State G → ℝ) (i : V) :
    0 ≤ mean (hardCore G u) (siteVariance G u i f) :=
  sum_nonneg fun X _ => mul_nonneg ((hc_prob G u hu).1 X) (siteVariance_nonneg G u i hu f X)

theorem forest_weighted_variance (hG : G.IsAcyclic) (S : Finset V) (u : V → ℝ) (f : State G → ℝ)
    {c K : ℝ} (hc : 1 < c) (hK : 0 < K) (hbudget : K/c ≤ K-1)
    (hu : ∀ k, 0 ≤ u k) (hu' : ∀ k, c*u k < 1) (hs : Supported u S)
    (hpos : ∀ k ∈ S, 0 < u k) :
    variance (hardCore G u) f ≤ ∑ k, rationalCost c K (u k) *
      mean (hardCore G u) (siteVariance G u k f) := by
  induction S using Finset.strongInductionOn generalizing u f
  next S ih =>
    by_cases hn : S.Nonempty
    swap
    · have hs0 := not_nonempty_iff_eq_empty.mp hn
      apply (Small.variance_compare (hc_prob G u hu) f (f (emptyState G))).trans
      have he : mean (hardCore G u) (fun X => (f X-f (emptyState G))^2) = 0 := by
        apply sum_eq_zero
        intro X _
        by_cases hx : X.val ⊆ S
        · have hx' : X = emptyState G := Subtype.ext (by simpa [hs0,emptyState] using hx)
          simp [hx']
        · simp [hardCore,weight_out G u hs X hx]
      rw [he]
      exact sum_nonneg fun k _ => mul_nonneg
        (zero_le_one.trans (rationalCost_ge_one (hu k) hc hK (hu' k) hbudget))
        (siteMean_nonneg G u hu f k)
    obtain ⟨i,j,hij⟩ := leaf_exists G hG S hn
    obtain ⟨j,hij,hjS⟩ : ∃ j, Leaf G S i j ∧ j ∈ S := by
      by_cases h : j ∈ S
      · exact ⟨j,hij,h⟩
      · exact ⟨i,⟨hij.1,Or.inl rfl,fun k hk ha => False.elim (h (hij.2.2 k hk ha ▸ hk))⟩,hij.1⟩
    let v := prune u i j
    let g := leafAverage G u i f
    have hv := prune_nonneg u i j hu
    have hvu (k : V) : v k ≤ u k := by
      unfold v prune
      split_ifs
      · exact hu _
      · exact div_le_self (hu _) (by linarith [hu i])
      · exact le_rfl
    have hv' (k : V) : c*v k < 1 :=
      (mul_le_mul_of_nonneg_left (hvu k) (zero_le_one.trans hc.le)).trans_lt (hu' k)
    have hvp (k : V) (hk : k ∈ S.erase i) : 0 < v k := by
      obtain ⟨hk₁,hk₂⟩ := mem_erase.mp hk
      have h := hpos k hk₂
      have h' := hu i
      simp only [v,prune,if_neg hk₁]
      split <;> positivity
    have hred := ih (S.erase i) (erase_ssubset hij.1) v g hv hv'
      (prune_supported u i j hs) hvp
    let D (k : V) := mean (hardCore G u) (siteVariance G u k f)
    let B (k : V) := rationalCost c K (u k)*D k
    let L (k : V) := rationalCost c K (v k)*mean (hardCore G v) (siteVariance G v k g)
    have hB₀ (k : V) : 0 ≤ B k := mul_nonneg
      (zero_le_one.trans (rationalCost_ge_one (hu k) hc hK (hu' k) hbudget))
      (siteMean_nonneg G u hu f k)
    have hLi : L i = 0 := by
      have he : v i = 0 := by simp [v,prune]
      simp only [L,siteVariance,he,zero_div,zero_mul,dite_eq_ite,ite_self,mean,mul_zero,sum_const_zero]
    have hOther (k : V) (hki : k ≠ i) (hkj : k ≠ j) : L k ≤ B k := by
      have he : v k = u k := by simp [v,prune,hki,hkj]
      dsimp only [L,B,D]
      rw [he]
      exact mul_le_mul_of_nonneg_left (leaf_other_site G u i j hij hu hs hki hkj f)
        (zero_le_one.trans (rationalCost_ge_one (hu k) hc hK (hu' k) hbudget))
    have hrem : (∑ k, L k)+D i ≤ ∑ k, B k := by
      rw [← sum_erase_add univ L (mem_univ i),hLi,add_zero,
        ← sum_erase_add univ B (mem_univ i)]
      by_cases heq : i = j
      · refine add_le_add (sum_le_sum (fun k hk => hOther k (ne_of_mem_erase hk)
          (heq ▸ ne_of_mem_erase hk))) ?_
        exact le_mul_of_one_le_left (siteMean_nonneg G u hu f i)
          (rationalCost_ge_one (hu i) hc hK (hu' i) hbudget)
      · have hjin : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm heq,mem_univ _⟩
        rw [← sum_erase_add (univ.erase i) L hjin,← sum_erase_add (univ.erase i) B hjin,
          add_assoc,add_assoc]
        apply add_le_add
        · exact sum_le_sum fun k hk => hOther k
            (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk)
        · have hpayment := leaf_parent_payment G u i j hij hu hs heq
            (hpos i hij.1) (hpos j hjS) hc hK hbudget (hu' i) (hu' j) f
          change L j ≤ B j+(rationalCost c K (u i)-1)*D i at hpayment
          unfold B at *
          linarith only [hpayment]
    rw [leaf_variance_decomposition G u i j hij hu hs]
    exact (add_le_add_right hred _).trans hrem

theorem forest_variance_below_one (hG : G.IsAcyclic) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : V → ℝ, (∀ k, 0 ≤ u k) → (∀ k, u k ≤ a) →
      ∀ f, variance (hardCore G u) f ≤ C*birthEnergy G u f := by
  let c := (1+1/a)/2
  let K := c/(c-1)
  have hc : 1 < c := by
    unfold c
    linarith only [(one_lt_div ha).mpr ha']
  have hca : c*a < 1 := by
    unfold c
    rw [show (1+1/a)/2*a = (a+1)/2 by field_simp [ha.ne']; ring]
    linarith only [ha']
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hc₁ : 0 < c-1 := sub_pos.mpr hc
  have hK : 0 < K := by unfold K; positivity
  have hbudget : K/c ≤ K-1 := by
    apply (div_le_iff₀ hc₀).mpr
    unfold K
    apply le_of_eq
    field_simp [hc₁.ne'] <;> ring
  let C := rationalCost c K a
  refine ⟨C,zero_lt_one.trans_le (rationalCost_ge_one ha.le hc hK hca hbudget),?_⟩
  intro u hu hu' f
  let S := univ.filter fun k => 0 < u k
  have hs : Supported u S := by
    intro k hk
    exact le_antisymm (le_of_not_gt fun h => hk (mem_filter.mpr ⟨mem_univ _,h⟩)) (hu k)
  have hx (k : V) : c*u k < 1 := (mul_le_mul_of_nonneg_left (hu' k) hc₀.le).trans_lt hca
  have h := forest_weighted_variance G hG S u f hc hK hbudget hu hx hs
    (fun k hk => (mem_filter.mp hk).2)
  refine h.trans ?_
  have he : birthEnergy G u f =
      ∑ k, mean (hardCore G u) (fun X => if hk : Available G X k then
        u k*(f (insertState G X k hk)-f X)^2 else 0) := by
    unfold birthEnergy mean
    simp only [mul_sum]
    rw [sum_comm]
  rw [he,mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hC : 0 ≤ C := zero_le_one.trans (rationalCost_ge_one ha.le hc hK hca hbudget)
  refine (mul_le_mul_of_nonneg_right (cost_monotone hc₀.le hK.le (hu' k) hca)
    (siteMean_nonneg G u hu f k)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ((hc_prob G u hu).1 X)
  by_cases hk : Available G X k
  · simp only [siteVariance,dif_pos hk]
    exact mul_le_mul_of_nonneg_right (div_le_self (hu k) (by linarith [hu k])) (sq_nonneg _)
  · simp [siteVariance,hk]

end
end Transition.Local

#print axioms Transition.Local.forest_variance_below_one
