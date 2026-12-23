import Transition.GeometryVacancyFineHitGrid
import Transition.GeometryVacancyRange
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}

open EscapeMarks

theorem paint_weight_eq (hd : 0 < d) (H Y : Finset (Fin n))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) (hsw : ∀ i ∉ H, w i = 0) :
    weight d ∘ paint d H Y w = rounded d ∘ w := by
  have he := congrFun (paint_weight hd H Y w
    (fun i => ⟨(hw i).1,by linarith [(hw i).2]⟩) hsw)
  simp only [Function.comp_apply] at he
  funext i
  simp only [Function.comp_apply,weight,he,
    min_eq_right ((rounded_bounds hd (hw i).1).2.1.trans (hw i).2)]

theorem marks_eq (d : ℕ) (G : Graph n) (w : Fin n → ℝ) (hy : Y ⊆ H) (i : Fin n) :
    marks G (paint d H Y w) (paintHit d) i = degreeInto G Y i := by
  simp only [marks,markFlag,paint_hit hy,sum_boole,degreeInto]
  congr 2
  ext j
  simp [and_comm]

def unoccupied (d : ℕ) (Y : Finset (Fin n)) (w : Fin n → ℝ) :=
  (d:ℝ)/n * ∑ i ∈ Y, (1-w i)

theorem lower_hits (hd : 0 < d) (hH : H.card < n) (hy : Y ⊆ H)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) :
    n*unoccupied d Y w - cutCount G H H ≤
      (n-H.card:ℝ)*(d*slotHits G d H Y w) := by
  have hp : 0 < (d:ℝ) := by positivity
  have hq : 0 < (n:ℝ)-H.card := sub_pos.mpr (Nat.cast_lt.mpr hH)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : H.filter (· ∈ Y) = Y := by ext i; simp only [mem_filter,and_iff_right_of_imp (fun hi => hy hi)]
  simp only [slotHits,graphSlot,id_eq,Nat.cast_sub hH.le,mul_ite,mul_zero,← sum_filter,he]
  rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hq hp).ne',unoccupied,
    ← mul_assoc,mul_div_cancel₀ _ hn.ne',mul_sum,expand_cut_sum]
  refine le_trans (sub_le_sub_left
    (sum_le_sum_of_subset_of_nonneg hy (fun i _ _ => Nat.cast_nonneg (α:=ℝ) (degreeInto G H i))) _) ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have h := rounded_bounds hd (hw i).1
  linarith only [mul_le_mul_of_nonneg_left h.2.1 hp.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (degreeInto G H i)) h.1]

theorem inputs (hd : 0 < d) (hH : H.card < n) (hy : Y ⊆ H)
    (hs : (H.card:ℝ) ≤ 0.01*n) (hy' : (d:ℝ)*Y.card ≤ 3*L d*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) (hsw : ∀ i ∉ H, w i = 0)
    (p : Palette d → ℝ) (hone : ∑ c, p c = 1)
    (hp : ∀ r : Palette d → ℝ, r none = 0 →
      Vacancy.expectation p r = graphSlot G d H (paint d H Y w) r) :
    Vacancy.expectation p (weight d) = slotMass G d H w ∧
    Vacancy.expectation p (fun c => 1-weight d c) = 1-slotMass G d H w ∧
    Vacancy.expectation p (fun c => (1-weight d c)*markFlag (paintHit d) c) = slotHits G d H Y w ∧
    d*Vacancy.expectation p (markFlag (paintHit d)) ≤ 4*L d := by
  have he := congrFun (paint_weight_eq hd H Y hw hsw)
  simp only [Function.comp_apply] at he
  have hm : Vacancy.expectation p (weight d) = slotMass G d H w := by
    rw [hp _ (by norm_num [weight,paintWeight])]
    simp only [graphSlot,slotMass,he,id_eq,Function.comp_apply]
  refine ⟨hm,?_,?_,?_⟩
  · rw [← hm]
    simp only [Vacancy.expectation,mul_sub,mul_one,sum_sub_distrib,hone]
  · rw [hp _ (by simp [markFlag,paintHit])]
    simp only [graphSlot,slotHits,markFlag,he,id_eq,mul_ite,mul_one,mul_zero,paint_hit hy]
  · have hq : 0 < (n:ℝ)-H.card := sub_pos.mpr (Nat.cast_lt.mpr hH)
    have he' : H.filter (· ∈ Y) = Y := by ext i; simp only [mem_filter,and_iff_right_of_imp (fun hi => hy hi)]
    rw [hp _ (by simp [markFlag,paintHit])]
    simp only [graphSlot,markFlag,paint_hit hy,mul_ite,mul_zero,mul_one,← sum_filter,he',
      Nat.cast_sub hH.le]
    rw [← mul_div_assoc,mul_comm (d:ℝ) _,mul_div_mul_right _ _ (by positivity : (d:ℝ) ≠ 0)]
    apply (div_le_iff₀ hq).mpr
    refine (sum_le_sum (g:=fun _ => (d:ℝ)) (fun i _ => sub_le_self _ (Nat.cast_nonneg _))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hl : 0 ≤ L d := log_nonneg (by exact_mod_cast hd)
    linarith only [hy',mul_le_mul_of_nonneg_right hs hl,mul_nonneg hl (Nat.cast_nonneg n)]

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.inputs
#print axioms Transition.Field.Fine.Hit.lower_hits
