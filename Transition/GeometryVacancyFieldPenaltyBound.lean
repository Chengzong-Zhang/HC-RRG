import Transition.GeometryVacancyFieldShift
import Transition.GeometryVacancyFieldTrim
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def BetaDegree (C : ℝ) (d : ℕ) :=
  ∀ z k b : ℝ, exp b ≤ 1.05 →
    power d (-(jointSmall C/10000))/2 ≤ h (b-z) →
    jointSmall C * k ≤ z → k ≤ 0.001*L d

theorem penalized (hC : 1 ≤ C) (r : Ready d (jointSmall C/10000))
    (hN : 1 ≤ N n d) (e : Equations G l p) {s : ℝ} (hs : Scale d s)
    (hprop : JointProperty d (jointKappa C) n G) (hβ : BetaDegree C d)
    (hin : ∀ i ∈ H, power d (-(jointSmall C/10000))/2 ≤ p i)
    (hH : (H.card:ℝ) ≤ 10*N n d*L d) (hb : 0.986*L d ≤ B d H p)
    (hv : ((violations d (jointSmall C/10000) G H p).card:ℝ) ≤
      2*(y d (jointSmall C/10000)*N n d)) :
    let y₀ := y d (jointSmall C/10000)
    let b := log l-max 0 (M d H p-√y₀)
    0.48 ≤ h b ∧ B d H p ≤ h b*s+power d (-jointKappa C/3)+2*y₀ := by
  intro y₀ b
  let V := violations d (jointSmall C/10000) G H p
  let U := H \ V
  let S := U.filter fun i => jointSmall C < p i
  let T := U \ S
  let q := fun i => z l (p i)-max 0 (M d H p-√y₀)
  have hq (i : Fin n) : h (b-q i) = p i := by
    unfold b q
    rw [sub_sub_sub_cancel_right,e.logistic]
  have hu : U ⊆ H := sdiff_subset
  have hs₁ : S ⊆ U := filter_subset _ _
  have ht : T ⊆ H := sdiff_subset.trans hu
  have hST : Disjoint S T := disjoint_sdiff
  have hU : S ∪ T = U := union_sdiff_of_subset hs₁
  have hp (i : Fin n) (hi : i ∈ S) : jointSmall C ≤ p i := (mem_filter.mp hi).2.le
  have hm (i : Fin n) (hi : i ∈ T) : p i ≤ 2*jointSmall C := by
    obtain ⟨hh,hnot⟩ := mem_sdiff.mp hi
    have h₀ : p i ≤ jointSmall C := le_of_not_gt (fun ht => hnot (mem_filter.mpr ⟨hh,ht⟩))
    linarith [(e.sites i).1]
  have hl : exp b ≤ 1.05 := by
    refine (exp_le_exp.mpr (sub_le_self (log l) (le_max_left (0:ℝ) (M d H p-√y₀)))).trans ?_
    rw [exp_log e.activity]
    exact e.bounded
  have hz (i : Fin n) (hi : i ∈ U) : jointSmall C*(∑ j ∈ S, adjacencyEntry G i j) ≤ q i := by
    refine shifted e i (hs₁.trans hu) hp (not_lt.mp (fun h => ?_))
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hu hi,h⟩)
  have hc := joint_cross_degree S T (d:=d) (G:=G) (fun i hi =>
    hβ _ _ _ hl ((hin i (ht hi)).trans_eq (hq i).symm) (hz i (sdiff_subset hi)))
  have h₁ := (joint_field_profile hprop r.hd r.logbig hN hs hC hl S T hST q
    (fun i hi => hz i (hs₁ hi)) (fun i hi => (hp i hi).trans_eq (hq i).symm)
    (fun i hi => (hq i).trans_le (hm i hi)) hc
    (by simp only [hq]; exact trim_T hC hN ht hH hm)).2
  simp only [hq,high_mass S T hST hU] at h₁
  have h₂ : B d H p ≤ B d U p+2*y₀ := trim_mass e hN (show V ⊆ H from filter_subset _ _) hv
  have hy : y₀ ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by linarith [r.pos])
  obtain ⟨_,h₃,_,h₄⟩ := h₁ (by linarith only [h₂,hb,hy,r.logbig])
  exact ⟨h₃,h₂.trans (add_le_add h₄ le_rfl)⟩
end
end Transition.Field
#print axioms Transition.Field.penalized
