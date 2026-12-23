import Transition.TreeLeafOtherSite
import Transition.TreeLeafRepair

namespace Transition.Local
open Classical P8Hardcore Finset TreeLeafVariance
noncomputable section
set_option maxHeartbeats 1000000

variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)
  (i j : V) {S : Finset V}

private theorem coefficient {a b c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) (hK : 0 < K)
    (ha' : c*a < 1) (hb' : c*b < 1) (hbudget : K/c ≤ K-1)
    (A B C : ℝ) :
    rationalCost c K (b/(1+a))*(b/(1+a)/(1+b/(1+a)))*
      (C-(A+a*B)/(1+a))^2 ≤
      rationalCost c K b*((b/(1+b)*(C-A)^2)/(1+a))+
        (rationalCost c K a-1)*((a/(1+a)*(B-A)^2)/(1+a)) := by
  have h := rational_leaf_inequality ha hb hc hK ha' hb' hbudget A B C
  rw [leaf_local_variance ha hb,parent_local_variance ha hb,reduced_variance ha hb] at h
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+b := by positivity
  have hZ : 0 < 1+a+b := by positivity
  have hy : 0 < 1+b/(1+a) := by positivity
  have hyZ : (1+b/(1+a))*(1+a) = 1+a+b := by field_simp [h₁.ne']
  have h' := mul_le_mul_of_nonneg_right h (div_nonneg hZ.le h₁.le)
  have hl :
      rationalCost c K (b/(1+a)) * (b*(1+a)/(1+a+b)^2*(C-(A+a*B)/(1+a))^2) *
        ((1+a+b)/(1+a)) =
      rationalCost c K (b/(1+a))*(b/(1+a)/(1+b/(1+a)))*(C-(A+a*B)/(1+a))^2 := by
    rw [div_div,mul_comm (1+a) (1+b/(1+a)),hyZ]
    field_simp [h₁.ne',hZ.ne'] <;> ring
  have hr :
      ((rationalCost c K a-1)*(a/((1+a)*(1+a+b))*(B-A)^2) +
        rationalCost c K b*(b/((1+b)*(1+a+b))*(C-A)^2))*((1+a+b)/(1+a)) =
      rationalCost c K b*((b/(1+b)*(C-A)^2)/(1+a))+
        (rationalCost c K a-1)*((a/(1+a)*(B-A)^2)/(1+a)) := by
    field_simp [h₁.ne',h₂.ne',hZ.ne'] <;> ring
  rwa [hl,hr] at h'

theorem rationalCost_ge_one {x c K : ℝ} (hx : 0 ≤ x) (hc : 1 < c)
    (hK : 0 < K) (hx' : c*x < 1) (hbudget : K/c ≤ K-1) :
    1 ≤ rationalCost c K x := by
  unfold rationalCost
  have hp : 0 < c := zero_lt_one.trans hc
  have hk₁ : 1 ≤ K := by linarith only [hbudget,div_nonneg hK.le hp.le]
  apply (le_div_iff₀ (sub_pos.mpr hx')).mpr
  have hcx := mul_nonneg hp.le hx
  have hkx := mul_nonneg hK.le hx
  nlinarith only [hk₁,hcx,hkx]

theorem leaf_parent_payment (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (hij : i ≠ j) (hi : 0 < u i) (hj : 0 < u j) {c K : ℝ}
    (hc : 1 < c) (hK : 0 < K) (hbudget : K/c ≤ K-1)
    (hi' : c*u i < 1) (hj' : c*u j < 1) (f : State G → ℝ) :
    rationalCost c K (prune u i j j) *
        mean (hardCore G (prune u i j)) (siteVariance G (prune u i j) j (leafAverage G u i f)) ≤
      rationalCost c K (u j) * mean (hardCore G u) (siteVariance G u j f) +
        (rationalCost c K (u i)-1) * mean (hardCore G u) (siteVariance G u i f) := by
  let v := prune u i j
  have hvj : prune u i j j = u j/(1+u i) := by simp [prune,Ne.symm hij]
  have hjS : j ∈ S := by by_contra h; exact hj.ne' (hs j h)
  have hA : G.Adj i j := hl.2.1.resolve_left hij
  have hposJ : 0 ≤ rationalCost c K (u j) :=
    zero_le_one.trans (rationalCost_ge_one hj.le hc hK hj' hbudget)
  have hposI : 0 ≤ rationalCost c K (u i)-1 :=
    sub_nonneg.mpr (rationalCost_ge_one hi.le hc hK hi' hbudget)
  rw [leaf_expected_value G u i j hl hu hs (siteVariance G u j f),
    leaf_expected_value G u i j hl hu hs (siteVariance G u i f)]
  simp only [mean,mul_sum,← mul_assoc,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  by_cases hX : X.val ⊆ S.erase i
  swap
  · have hp : Supported v (S.erase i) := prune_supported u i j hs
    simp [v,hardCore,weight_out G v hp X hX]
  have hprob : 0 ≤ hardCore G v X := (hc_prob G v (prune_nonneg u i j hu)).1 X
  simp only [mul_assoc, mul_left_comm (rationalCost c K _),
    mul_left_comm (rationalCost c K _ - 1), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hprob
  by_cases hJ : Available G X j
  swap
  · rw [siteVariance,dif_neg hJ,mul_zero]
    exact add_nonneg (mul_nonneg hposJ (average_site_nonneg G u i j hu f X))
      (mul_nonneg hposI (average_site_nonneg G u i i hu f X))
  let Y := insertState G X j hJ
  have hXS : X.val ⊆ S := hX.trans (erase_subset _ _)
  have hI₀ : i ∉ X.val := fun hiX => (mem_erase.mp (hX hiX)).1 rfl
  have hI := (leaf_available G i j hl X hI₀ hXS).mpr hJ.1
  let W := insertState G X i hI
  have hy : ¬ Available G Y i := fun h => ((available_insert_iff G X j i hJ).mp h).2.1 hA
  have hwi : ¬ Available G W i := fun h => h.1 (mem_insert_self _ _)
  have hwj : ¬ Available G W j := fun h => ((available_insert_iff G X i j hI).mp h).2.1 hA.symm
  have hmeanY : leafAverage G u i f Y = f Y := dif_neg hy
  have hmeanX : leafAverage G u i f X = (f X+u i*f W)/(1+u i) := dif_pos hI
  have hJcost : leafAverage G u i (siteVariance G u j f) X =
      (u j/(1+u j)*(f Y-f X)^2)/(1+u i) := by
    unfold leafAverage
    rw [dif_pos hI]
    change (siteVariance G u j f X+u i*siteVariance G u j f W)/(1+u i) = _
    simp only [siteVariance,dif_pos hJ,dif_neg hwj,mul_zero,add_zero,Y]
  have hIcost : leafAverage G u i (siteVariance G u i f) X =
      (u i/(1+u i)*(f W-f X)^2)/(1+u i) := by
    unfold leafAverage
    rw [dif_pos hI]
    change (siteVariance G u i f X+u i*siteVariance G u i f W)/(1+u i) = _
    simp only [siteVariance,dif_pos hI,dif_neg hwi,mul_zero,add_zero,W]
  rw [siteVariance,dif_pos hJ,hvj,hJcost,hIcost]
  change rationalCost c K (u j/(1+u i)) *
      (u j/(1+u i)/(1+u j/(1+u i))*(leafAverage G u i f Y-leafAverage G u i f X)^2) ≤ _
  rw [hmeanY,hmeanX]
  exact (by simpa only [mul_assoc] using coefficient hi hj hc hK hi' hj' hbudget (f X) (f W) (f Y))

end
end Transition.Local

#print axioms Transition.Local.leaf_parent_payment
