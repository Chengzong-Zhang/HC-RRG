import Transition.GeometryVacancyMass

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ}

theorem degree_le (hG : ∀ i, (G.neighborSet i).ncard = d) (H : Finset (Fin n)) (i : Fin n) :
    degreeInto G H i ≤ d := by
  have hh : (↑(univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by
    ext j
    simp
  have hd := hG i
  rw [← hh,Set.ncard_coe_Finset] at hd
  exact (card_le_card (filter_subset_filter _ (subset_univ H))).trans_eq hd

theorem slot_ranges (hd : 0 < d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hH : H.card < n) (hh : 2*H.card ≤ n) (Y : Finset (Fin n))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) :
    0 ≤ slotMass G d H w ∧ 0 ≤ slotHits G d H Y w ∧
    slotHits G d H Y w ≤ 1-slotMass G d H w := by
  have h (i : Fin n) : 0 ≤ (d:ℝ)-degreeInto G H i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (degree_le hG H i))
  have hr (i : Fin n) : 0 ≤ rounded d (w i) ∧ rounded d (w i) ≤ 1 :=
    ⟨(rounded_bounds hd (hw i).1).1,
      (rounded_bounds hd (hw i).1).2.1.trans ((hw i).2.trans (by norm_num))⟩
  have hk : 0 < n-H.card := by omega
  have hp : 0 < ((n-H.card:ℕ):ℝ)*d := by positivity
  simp only [slotMass,slotHits,graphSlot,Function.comp_apply,id_eq]
  refine ⟨div_nonneg (sum_nonneg (fun i _ => mul_nonneg (h i) (hr i).1)) hp.le,
    div_nonneg (sum_nonneg (fun i _ => mul_nonneg (h i) ?_)) hp.le,?_⟩
  · split
    · exact sub_nonneg.mpr (hr i).2
    · exact le_rfl
  rw [le_sub_iff_add_le,← add_div,div_le_one hp,← sum_add_distrib]
  have htot : ∑ _i ∈ H, (d:ℝ) ≤ ((n-H.card:ℕ):ℝ)*d := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum ?_) htot
  intro i _
  rw [← mul_add]
  refine (mul_le_of_le_one_right (h i) ?_).trans (sub_le_self _ (Nat.cast_nonneg _))
  split
  · exact (sub_add_cancel _ _).le
  · exact (zero_add _).le.trans (hr i).2

def wMean (Y : Finset (Fin n)) (w : Fin n → ℝ) := (∑ i ∈ Y, w i)/(Y.card:ℝ)

theorem slot_hits_bound (hd : 0 < d) (hH : H.card < n) (hy : Y ⊆ H)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514)
    {a : ℝ} (ha : 0 ≤ a)
    (hout : ∀ i ∈ Y, a*d ≤ (d:ℝ)-degreeInto G H i) :
    a*d*(Y.card:ℝ)*(1-wMean Y w) ≤ (n-H.card:ℝ)*(d*slotHits G d H Y w) := by
  have hp : 0 < (d:ℝ) := by positivity
  have hq : 0 < (n:ℝ)-H.card := sub_pos.mpr (Nat.cast_lt.mpr hH)
  have he : H.filter (· ∈ Y) = Y := by ext i; simp only [mem_filter,and_iff_right_of_imp (fun hi => hy hi)]
  have hc : (Y.card:ℝ)*wMean Y w = ∑ i ∈ Y, w i := by
    by_cases h : Y.card = 0
    · simp [card_eq_zero.mp h]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)
  have hg : a*d*(Y.card:ℝ)*(1-wMean Y w) = ∑ i ∈ Y, a*d*(1-w i) := by
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← hc]
    ring
  rw [hg]
  simp only [slotHits,graphSlot,id_eq,Nat.cast_sub hH.le,mul_ite,mul_zero,← sum_filter,he]
  rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hq hp).ne']
  refine sum_le_sum (fun i hi => ?_)
  exact mul_le_mul (hout i hi) (sub_le_sub le_rfl (rounded_bounds hd (hw i).1).2.1)
    (sub_nonneg.mpr ((hw i).2.trans (by norm_num))) ((mul_nonneg ha hp.le).trans (hout i hi))

end
end Transition.Vacancy
#print axioms Transition.Vacancy.slot_ranges
#print axioms Transition.Vacancy.slot_hits_bound

