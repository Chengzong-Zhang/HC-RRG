import Transition.GeometryVacancyPalette
import Transition.GeometryVacancyMeans

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ}

def mass (d : ℕ) (w : Fin n → ℝ) := (d:ℝ)/n * ∑ i, w i

def slotMass (G : Graph n) (d : ℕ) (H : Finset (Fin n)) (w : Fin n → ℝ) :=
  graphSlot G d H (rounded d ∘ w) id

def slotHits (G : Graph n) (d : ℕ) (H Y : Finset (Fin n)) (w : Fin n → ℝ) :=
  graphSlot G d H id (fun i => if i ∈ Y then 1-rounded d (w i) else 0)

theorem moment_weight (hd : 0 < d) (H Y : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    graphMoment G d H (paint d H Y w) none (paintWeight d) = slotMass G d H w := by
  have hh := congrFun (paint_weight hd H Y w hw hs)
  simp only [Function.comp_apply] at hh
  simp only [graphMoment,show paintWeight d none = 0 by rfl,sub_zero,zero_add,slotMass,graphSlot,id_eq,Function.comp_apply,hh]

theorem moment_factor (hd : 0 < d) (H Y : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    graphMoment G d H (paint d H Y w) none (fun c => 1-paintWeight d c) =
      1-slotMass G d H w := by
  have hh := congrFun (paint_weight hd H Y w hw hs)
  simp only [Function.comp_apply] at hh
  simp only [graphMoment,show paintWeight d none = 0 by rfl,sub_zero,slotMass,graphSlot,id_eq,Function.comp_apply,hh,
    sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,mul_neg,sum_neg_distrib,neg_div]
  <;> ring

theorem moment_hits (hd : 0 < d) (hY : Y ⊆ H) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    graphMoment G d H (paint d H Y w) none
      (fun c => if paintHit d c then 1-paintWeight d c else 0) =
      slotHits G d H Y w := by
  have hh := congrFun (paint_weight hd H Y w hw hs)
  simp only [Function.comp_apply] at hh
  simp only [graphMoment,show ¬paintHit d none by exact id,if_false,sub_zero,zero_add,slotHits,graphSlot,id_eq,
    paint_hit hY,hh]

theorem slot_eq (hd : 0 < d) (hH : H.card < n) :
    (n-H.card:ℝ)*(d*slotMass G d H w) =
      n * mass d (rounded d ∘ w) - ∑ i ∈ H, (degreeInto G H i:ℝ)*rounded d (w i) -
        d * ∑ i ∈ univ \ H, rounded d (w i) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (d:ℝ) := by positivity
  have hq : 0 < (n:ℝ)-H.card := sub_pos.mpr (Nat.cast_lt.mpr hH)
  simp only [slotMass,graphSlot,Nat.cast_sub hH.le,id_eq,Function.comp_apply,mass,
    sub_mul (d:ℝ),sum_sub_distrib,← mul_sum]
  rw [← sum_sdiff (subset_univ H) (f:=fun i => rounded d (w i))]
  field_simp
  ring

theorem slot_bounds (hd : 0 < d) (hH : H.card < n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    let t := (n-H.card:ℝ)*(d*slotMass G d H w)
    n*(mass d w-1/(d:ℝ)^2)-cutCount G H H ≤ t ∧ t ≤ n*mass d w := by
  intro t
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hh := rounded_mass w hd (fun i => (hw i).1)
  rw [Fintype.card_fin,mul_sub] at hh
  have h₁ : 0 ≤ mass d w-mass d (rounded d ∘ w) ∧
      mass d w-mass d (rounded d ∘ w) ≤ 1/(d:ℝ)^2 := hh
  have h₂ : ∑ i ∈ univ \ H, rounded d (w i) = 0 :=
    sum_eq_zero (fun i hi => by simp [hs i (mem_sdiff.mp hi).2,rounded])
  have h₃ : 0 ≤ ∑ i ∈ H, (degreeInto G H i:ℝ)*rounded d (w i) :=
    sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (rounded_bounds hd (hw i).1).1)
  have h₄ : ∑ i ∈ H, (degreeInto G H i:ℝ)*rounded d (w i) ≤ cutCount G H H := by
    rw [expand_cut_sum]
    exact sum_le_sum (fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((rounded_bounds hd (hw i).1).2.1.trans ((hw i).2.trans (by norm_num))))
  unfold t
  rw [slot_eq hd hH,h₂,mul_zero,sub_zero]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁.1 hn,
    mul_le_mul_of_nonneg_left h₁.2 hn,h₃,h₄]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.slot_bounds

