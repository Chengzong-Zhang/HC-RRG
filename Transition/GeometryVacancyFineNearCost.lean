import Transition.GeometryVacancyFineNearMoment
import Transition.GeometryVacancyFineNearPoint
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {x y : Fin n → ℝ}

theorem avg_sub (d : ℕ) (x y : Fin n → ℝ) :
    avg d (fun i => x i - y i) = avg d x - avg d y := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem admissible_le (hy : admissible d y) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ y i) : admissible d x :=
  ⟨fun i => ⟨(hx i).1,(hx i).2.trans (hy.1 i).2⟩,
    (avg_mono d (fun i => (hx i).2)).trans hy.2.1,
    (avg_mono d (fun i => pow_le_pow_left₀ (hx i).1 (hx i).2 2)).trans hy.2.2⟩

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem admissible_R : admissible d (crop d G H p) :=
  ⟨fun i => ⟨(W.R_bounds i).1,(W.R_bounds i).2.trans
    (W.q.mono (by norm_num : (0.245:ℝ) ≤ 0.247))⟩,
    W.crop_bound.trans (by nlinarith only [W.q.hl]),
    W.crop_mean.2.trans (W.q.mono (by norm_num : (0.489:ℝ) ≤ 0.492))⟩

theorem centered (hx : admissible d x) :
    |avg d (fun i => x i*(row G (Field.low (· ∈ H) p) i-M d H p))| ≤ power d (-0.244) := by
  have h := uniform_cut W.q W.cut hx W.admissible_m
  rw [avg_mass d (Field.low (· ∈ H) p)] at h
  exact h

theorem errors (hx : admissible d x) :
    avg d (fun i => x i*cost d G l H p i) ≤ power d (-0.244) := by
  let a := 8*power d (-0.245)
  let b := L d+M d H p
  let m := Field.low (· ∈ H) p
  let D := power d (-0.245)
  have hD : 0 ≤ D := rpow_nonneg W.q.hp.le _
  have hl := W.q.hl
  have hl' := zero_le_one.trans hl
  have hm := W.small_mass
  have ha : 0 ≤ a := mul_nonneg (by norm_num) hD
  have hb : 0 ≤ b := add_nonneg hl' hm.1.le
  have h₁ (i) : x i*cost d G l H p i ≤
      a*(x i*(row G m i-M d H p))+a*b*x i+2*D*mismatch G l p i := by
    have hh := mul_le_mul_of_nonneg_right (hx.1 i).2
      (show 0 ≤ mismatch G l p i from abs_nonneg _)
    unfold a b m D cost
    linarith only [hh]
  have h₂ := avg_mono d h₁
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_mass d (mismatch G l p)] at h₂
  have h₃ : power d (-0.244) ≤ 1 := rpow_le_one_of_one_le_of_nonpos W.q.one (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left (((abs_le.mp (W.centered hx)).2).trans h₃) ha
  have h₅ := mul_le_mul_of_nonneg_left hx.2.1 (mul_nonneg ha hb)
  have h₆ := mul_le_mul_of_nonneg_left (show Vacancy.mass d (mismatch G l p) ≤ 1 from W.hm)
    (show 0 ≤ 2*D by positivity)
  have h₇ := mul_le_mul_of_nonneg_left (show b ≤ 2*L d by unfold b; linarith only [hl,hm.2])
    (show 0 ≤ D*L d^2 by positivity)
  have h₈ := W.q.absorb (by decide : 3 ≤ 22) (by norm_num : (200:ℝ) ≤ 1000000000)
    (by norm_num : (0.0001:ℝ) ≤ 0.245-0.244)
  have h₉ := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n:=3)) hD
  unfold m D a at *
  linarith only [h₂,h₄,h₅,h₆,h₇,h₈,h₉,hD]


end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.errors
