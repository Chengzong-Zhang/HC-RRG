import Transition.GeometryVacancyFineLocal
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}

theorem mass_eq (d : ℕ) (S : Finset (Fin n)) (p : Fin n → ℝ) :
    B d S p = (∑ i ∈ S, p i)/N n d := by
  simpa using (high_mass (d:=d) (p:=p) S ∅ (by simp) (union_empty S)).symm

theorem mass_light (r : Ready d β) (hL : 1000000000000 ≤ L d)
    (e : Supersolution G l p) (hc : CriticalCut 1000 (1/2) d G)
    (h : ∀ i ∈ S, power d (-β)/2 ≤ p i ∧ p i ≤ a₀) :
    B d S p ≤ 0.0000001*L d := by
  have h₀ (i) (hi : i ∈ S) : 0 ≤ p i ∧ p i ≤ a₀ := ⟨(e.sites i).1.le,(h i hi).2⟩
  have h₁ := (abs_le.mp (critical_weighted hc S (by norm_num [a₀]) p p h₀ h₀)).1
  have h₂ (i) (hi : i ∈ S) :
      (∑ j ∈ S, adjacencyEntry G i j*p j) ≤ 0.00000000105*L d := by
    refine le_trans ?_ (row_high r hL e (h i hi).1)
    have he : row G p i = ∑ j, adjacencyEntry G i j*p j := by
      simp only [row,neighbors,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter]
    rw [he]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
    intro j _ _
    unfold adjacencyEntry
    split <;> simp [(e.sites j).1.le]
  have h₃ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h₂ i hi) (e.sites i).1.le
  rw [← sum_mul] at h₃
  rw [mass_eq]
  have hp : 0 ≤ ∑ i ∈ S, p i := sum_nonneg fun i _ => (e.sites i).1.le
  rcases hp.eq_or_lt with he|hp'
  · rw [← he,zero_div]
    linarith
  apply le_of_mul_le_mul_left _ hp'
  unfold a₀ at h₁
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁,h₃,mul_nonneg hp (by linarith : 0 ≤ L d)]

def strong (p : Fin n → ℝ) := univ.filter fun i => 0.35 < p i

def bounded (d n : ℕ) (G : Graph n) :=
  ∀ S : Finset (Fin n), (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry G i j ≤ K) →
    S.card ≤ 2.01*(n:ℝ)*L d/d

theorem strong_lower_with_slack (r : Ready d β) (hL : 1000000000000 ≤ L d)
    (e : Supersolution G l p) (hc : CriticalCut 1000 (1/2) d G)
    (hb : bounded d n G) (hθ : l/(1+l) ≤ 0.5001)
    (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i) (hm : 0.9999993*L d ≤ B d H p)
    (hn : 0 < n) : 1.95*L d ≤ (strong p).card/N n d := by
  let Q := H.filter fun i => a₀ ≤ p i
  let R := H \ Q
  have hQ : (Q.card:ℝ) ≤ 2.01*(n:ℝ)*L d/d :=
    hb Q (large_deg e (fun i hi => (mem_filter.mp hi).2))
  have hR : B d R p ≤ 0.0000001*L d := by
    refine mass_light r hL e hc ?_
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact ⟨hin i h₁,le_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))⟩
  have h₀ (i) : p i ≤ 0.35+(if i ∈ strong p then 0.1501 else 0) := by
    split
    · linarith [(e.sites i).2]
    · rename_i h
      have hh : p i ≤ 0.35 := le_of_not_gt fun hu => h (mem_filter.mpr ⟨mem_univ _,hu⟩)
      linarith
  have h₁ := sum_le_sum (s:=Q) fun i _ => h₀ i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at h₁
  have h₂ : ((Q.filter fun i => i ∈ strong p).card:ℝ) ≤ (strong p).card :=
    Nat.cast_le.mpr (card_le_card fun _ hi => (mem_filter.mp hi).2)
  have hd := r.hp
  have hN : 0 < N n d := by unfold N; positivity
  have h₃ : (Q.card:ℝ) ≤ 2.01*L d*N n d := hQ.trans_eq (by unfold N; ring)
  rw [mass_eq,div_le_iff₀ hN] at hR
  rw [← high_mass R Q sdiff_disjoint (sdiff_union_of_subset (filter_subset _ _)),le_div_iff₀ hN] at hm
  rw [le_div_iff₀ hN]
  linarith only [hR,h₁,h₂,h₃,hm,mul_nonneg (by linarith : 0 ≤ L d) hN.le]

theorem strong_lower (r : Ready d β) (hL : 1000000000000 ≤ L d)
    (e : Supersolution G l p) (hc : CriticalCut 1000 (1/2) d G)
    (hb : bounded d n G) (hθ : l/(1+l) ≤ 0.5001)
    (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i) (hm : 0.9999994*L d ≤ B d H p)
    (hn : 0 < n) : 1.95*L d ≤ (strong p).card/N n d  :=
  strong_lower_with_slack r hL e hc hb hθ hin
    ((show 0.9999993*L d ≤ 0.9999994*L d by linarith [r.hL]).trans hm) hn

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.strong_lower

