import Transition.GeometryVacancyFineLight
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}

def deficit (d : ℕ) (θ : ℝ) (p : Fin n → ℝ) :=
  (∑ i ∈ strong p, (θ-p i))/N n d

theorem strong_zero (e : Supersolution G l p) (hθ : l/(1+l) ≤ 0.5001) :
    cutCount G (strong p) (strong p) = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  apply if_neg
  intro he
  have h := (edge e he).trans (mul_le_mul_of_nonneg_right hθ
    (by linarith [(e.range j).2] : 0 ≤ 1-p j))
  linarith only [h,(mem_filter.mp hi).2,(mem_filter.mp hj).2]

theorem cross (r : Ready d β) (hL : 1000000000000 ≤ L d) (e : Supersolution G l p)
    (hu : ∀ i ∈ S, power d (-β)/2 ≤ p i) :
    cutCount G (strong p) S / N n d ≤ 0.000000003*L d*(S.card/N n d) := by
  have h₁ (i) (hi : i ∈ S) : (∑ j ∈ strong p, adjacencyEntry G j i) ≤ 0.000000003*L d := by
    have h := (row_lower e (S:=strong p) (a:=0.35) (fun j hj => (mem_filter.mp hj).2.le) i).trans
      (row_high r hL e (hu i hi))
    simp only [adjacencyEntry,G.adj_comm _ i]
    unfold adjacencyEntry at h
    linarith only [h]
  rw [cutCount,sum_comm,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by unfold N; positivity)
  exact (sum_le_sum h₁).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem strong_subset (r : Ready d β) (hout : ∀ i ∉ H, p i ≤ power d (-β)) :
    strong p ⊆ H := by
  intro i hi
  by_contra h
  have h₁ : power d (-β) ≤ tiny d β :=
    rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])
  linarith only [(mem_filter.mp hi).2,hout i h,h₁,r.negligible]

theorem strong_weight (r : Ready d β) (hout : ∀ i ∉ H, p i ≤ power d (-β)) :
    B d H p ≤ θ*((strong p).card/N n d)-deficit d θ p+
      0.35*((H \ strong p).card/N n d) := by
  have hw : (∑ i ∈ H \ strong p, p i) ≤ 0.35*((H \ strong p).card:ℝ) := by
    refine (sum_le_sum (g:=fun _ => (0.35:ℝ)) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])
    intro i hi
    exact le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [mass_eq,← sum_sdiff (strong_subset r hout),deficit,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_div_assoc,← mul_div_assoc,← sub_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold N; positivity)
  linarith only [hw]

def Saturated (d : ℕ) (θ : ℝ) (H : Finset (Fin n)) (p : Fin n → ℝ) :=
  let t := (strong p).card/N n d
  let u := (H \ strong p).card/N n d
  ∀ s, Scale d s → 1.95*L d ≤ t ∧ t ≤ s+power d (-0.01) ∧
    u ≤ 1.1*max 0 (s-t)+power d (-0.01) ∧
    B d H p ≤ θ*s-deficit d θ p-0.04*max 0 (s-t)+power d (-0.01)

theorem saturated_with_slack (r : Ready d β) (hL : 1000000000000 ≤ L d)
    (e : Supersolution G l p) (hc : CriticalCut 1000 (1/2) d G)
    (hb : bounded d n G) (hj : JointEvent d n G)
    (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i) (hout : ∀ i ∉ H, p i ≤ power d (-β))
    (hm : 0.9999993*L d ≤ B d H p) (hn : 0 < n) :
    Saturated d (l/(1+l)) H p := by
  intro s hs
  have ht := strong_lower_with_slack r hL e hc hb hθ' hin hm hn
  have hz := strong_zero e hθ'
  have h₁ := hj (strong p) ∅ (by simp) hz
  simp only [cutCount,sum_empty,sum_const_zero,card_empty,Nat.cast_zero,zero_div] at h₁
  have h₂ := hj (strong p) (H \ strong p) sdiff_disjoint.symm hz
  obtain ⟨⟨hu,hv⟩,hw⟩ := saturation r.hd r.logbig hs ht (by unfold N; positivity)
    (cross r hL e (S:=H \ strong p) (fun i hi => hin i (mem_sdiff.mp hi).1))
    h₂ h₁ hθ hθ' (strong_weight r hout)
  exact ⟨ht,hu,hv,hw⟩

theorem saturated (r : Ready d β) (hL : 1000000000000 ≤ L d)
    (e : Supersolution G l p) (hc : CriticalCut 1000 (1/2) d G)
    (hb : bounded d n G) (hj : JointEvent d n G)
    (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i) (hout : ∀ i ∉ H, p i ≤ power d (-β))
    (hm : 0.9999994*L d ≤ B d H p) (hn : 0 < n) :
    Saturated d (l/(1+l)) H p  :=
  saturated_with_slack r hL e hc hb hj hθ hθ' hin hout
    ((show 0.9999993*L d ≤ 0.9999994*L d by linarith [r.hL]).trans hm) hn

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.saturated
