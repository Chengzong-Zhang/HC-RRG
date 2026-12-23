import Transition.GeometryVacancyFineNearTrial
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {Y : Finset (Fin n)}

def holes (d : ℕ) (Y : Finset (Fin n)) (p : Fin n → ℝ) :=
  (∑ i ∈ Y, (1-p i))/N n d

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem holes_bounds (hy : Y ⊆ top p) : 0 ≤ holes d Y p ∧ holes d Y p ≤ 3*L d := by
  unfold holes
  refine ⟨div_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr ((W.e.range i).2.trans (by norm_num)))
    W.hN.le,le_trans ?_ ((size_mono d hy).trans W.htop.2)⟩
  apply div_le_div_of_nonneg_right _ W.hN.le
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=Y) (fun i _ =>
    sub_le_self (1:ℝ) (W.e.sites i).1.le)

theorem vacancy_bound (hy : Y ⊆ top p) :
    (d:ℝ)*exp (-B d H p)*holes d Y p-power d (-0.243) ≤ avg d (trial d G H Y p) := by
  have h := (W.tests hy).2.2
  have he : Hit.unoccupied d Y (high (· ∈ H) p) = holes d Y p := by
    unfold Hit.unoccupied holes
    rw [avg_helper]
    have he' : (∑ i ∈ Y, (1-high (· ∈ H) p i)) = ∑ i ∈ Y, (1-p i) :=
      sum_congr rfl fun i hi => by rw [high,if_pos (W.covers (hy hi))]
    rw [he']
    ring
  rw [he] at h
  rw [avg,avg_helper]
  exact h

theorem hit_bound (hy : Y ⊆ top p) :
    M d H p*holes d Y p-power d (-0.242) ≤
      (∑ i ∈ Y, row G (Field.low (· ∈ H) p) i)/N n d := by
  refine le_trans ?_ (W.hit Y)
  have h₁ := mul_le_mul_of_nonneg_left (W.vacancy_bound hy)
    (show 0 ≤ factor d l H p by linarith only [W.factor_bounds.1])
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp W.matching).2 (W.holes_bounds hy).1
  unfold target at h₂
  have hp : 0 ≤ power d (-0.243) := rpow_nonneg W.q.hp.le _
  have h₃ := mul_le_mul_of_nonneg_left (W.holes_bounds hy).2 hp
  have h₄ := mul_le_mul_of_nonneg_right W.factor_bounds.2 hp
  have h₅ := mul_le_mul W.factor_bounds.2 (W.q.mono (by norm_num : (0.243:ℝ) ≤ 0.244))
    (rpow_nonneg W.q.hp.le _) (by norm_num)
  have h₆ := W.q.absorb (by decide : 1 ≤ 22)
    (by norm_num : (20:ℝ) ≤ 1000000000) (by norm_num : (0.0001:ℝ) ≤ 0.243-0.242)
  rw [pow_one] at h₆
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,le_mul_of_one_le_left hp W.q.hl,hp]

theorem shortfall (hy : Y ⊆ top p) (hz : ∀ i ∈ Y, z l (p i) < M d H p) :
    (∑ i ∈ Y, (M d H p-z l (p i)))/N n d ≤ 3*power d (-0.242) := by
  have h₁ (i) (hi : i ∈ Y) : 0.499*(M d H p-z l (p i)) + row G (Field.low (· ∈ H) p) i ≤
      M d H p*(1-p i) := by
    have hh : 0.499 ≤ 1-p i := by linarith only [(W.e.sites i).2,W.θhi]
    linarith only [row_high_bound W.e H i,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hz i hi).le)]
  have h₂ := div_le_div_of_nonneg_right (sum_le_sum h₁) W.hN.le
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_div,mul_div_assoc,mul_div_assoc] at h₂
  have h₃ := W.hit_bound hy
  unfold holes at h₃
  linarith only [h₂,h₃,show 0 ≤ power d (-0.242) from rpow_nonneg W.q.hp.le _]

end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.shortfall
