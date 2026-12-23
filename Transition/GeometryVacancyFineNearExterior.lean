import Transition.GeometryVacancyFineNearCase
import Transition.GeometryVacancyFineNearDeficit
import Transition.GeometryVacancyFineNearPower
import Transition.GeometryVacancyFineNearLow
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


def avg (d : ℕ) (x : Fin n → ℝ) := (∑ i, x i)/N n d

theorem avg_mass (d : ℕ) (x : Fin n → ℝ) : avg d x = Vacancy.mass d x := by
  unfold avg N Vacancy.mass
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

def bad (d : ℕ) (G : Graph n) (p : Fin n → ℝ) (i : Fin n) :=
  i ∉ top p ∧ (degreeInto G (top p) i:ℝ) < 0.36*L d

def crop (d : ℕ) (G : Graph n) (H : Finset (Fin n)) (p : Fin n → ℝ) :=
  Hit.R d G H (high (· ∈ H) p)

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem m_bounds (i : Fin n) : 0 ≤ Field.low (· ∈ H) p i ∧ Field.low (· ∈ H) p i ≤ power d (-0.245) :=
  low_range W.e.range W.low (rpow_nonneg W.q.hp.le _) i

theorem R_bounds (i : Fin n) : 0 ≤ crop d G H p i ∧ crop d G H p i ≤ power d (-0.247) := by
  refine ⟨le_min ?_ (rpow_nonneg W.q.hp.le _),min_le_right _ _⟩
  unfold raw
  split
  · exact prod_nonneg fun j _ => sub_nonneg.mpr
      ((high_range (· ∈ H) W.e.range j).2.trans (by norm_num))
  · exact le_rfl

theorem exceptional_cost {t : ℝ} (ht : 0 ≤ t) :
    avg d (fun i => if bad d G p i then t else 0) ≤ L d^4*t := by
  unfold avg
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_le_iff₀ W.hN]
  have hb : ((univ.filter (bad d G p)).card:ℝ) ≤ L d^4*N n d := by
    have he : univ.filter (bad d G p) = univ.filter (fun i => i ∉ top p ∧
        (degreeInto G (top p) i:ℝ) < 0.36*L d) := by ext; simp [bad]
    rw [he]
    exact W.exceptional
  linarith only [mul_le_mul_of_nonneg_right hb ht]

theorem small_mass : 0 < M d H p ∧ M d H p ≤ 0.0002 := by
  let m := Field.low (· ∈ H) p
  let D := power d (-0.245)
  have hD : 0 ≤ D := rpow_nonneg W.q.hp.le _
  have hl := zero_le_one.trans W.q.hl
  have h₁ (i : Fin n) : 0.36*L d*m i ≤
      (degreeInto G (top p) i:ℝ)*m i+0.36*L d*(if bad d G p i then D else 0) := by
    by_cases hi : i ∈ H
    · have hz : m i = 0 := if_pos hi
      rw [hz,mul_zero,mul_zero,zero_add]
      split <;> positivity
    by_cases hb : bad d G p i
    · rw [if_pos hb]
      exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (W.m_bounds i).1)
        (mul_le_mul_of_nonneg_left (W.m_bounds i).2 (by positivity))
    rw [if_neg hb,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (fun hh =>
      hb ⟨fun h => hi (W.covers h),hh⟩)) (W.m_bounds i).1
  have h₂ := sum_le_sum (s:=univ) (fun i _ => h₁ i)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h₂
  have h₃ := div_le_div_of_nonneg_right h₂ W.hN.le
  rw [add_div,mul_div_assoc,mul_div_assoc] at h₃
  have h₄ := (W.exceptional_cost hD).trans (W.q.decay (by decide : 4 ≤ 22)
    (by norm_num : (0.0001:ℝ) ≤ 0.245))
  have h₅ := charged W.e d H
  rw [mul_div_assoc] at h₅
  change 0.36*L d*avg d m ≤ _+0.36*L d*avg d _ at h₃
  change 0 < Vacancy.mass d m ∧ Vacancy.mass d m ≤ _
  rw [← avg_mass]
  constructor
  · obtain ⟨i⟩ := W.nonempty
    exact div_pos (sum_pos' (fun j _ => (W.m_bounds j).1)
      ⟨i.val,mem_univ _,by simpa only [m,Field.low,if_neg i.property] using (W.e.sites i.val).1⟩) W.hN
  apply le_of_mul_le_mul_left _ (show 0 < L d by linarith [W.q.hl])
  unfold m at *
  linarith only [h₃,h₅,mul_le_mul_of_nonneg_left h₄ hl,
    W.hot.2.2.2.2.2,W.q.loghi,W.q.hl,le_max_left (0:ℝ) (s-size d (strong p))]

end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.small_mass
