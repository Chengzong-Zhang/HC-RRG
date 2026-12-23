import Transition.GeometryVacancyFieldSites
import Transition.GeometryVacancyFieldExterior

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def B (d : ℕ) (H : Finset (Fin n)) (p : Fin n → ℝ) := Vacancy.mass d (high (· ∈ H) p)
def M (d : ℕ) (H : Finset (Fin n)) (p : Fin n → ℝ) := Vacancy.mass d (low (· ∈ H) p)

theorem mass_split (d : ℕ) (H : Finset (Fin n)) (p : Fin n → ℝ) :
    Vacancy.mass d p = B d H p + M d H p := by
  unfold B M Vacancy.mass
  rw [← mul_add,← sum_add_distrib]
  apply congrArg
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ H <;> simp [high,low,hi]

theorem high_mass (S T : Finset (Fin n)) (hst : Disjoint S T) (hU : S ∪ T = H) :
    ((∑ i ∈ S, p i)+∑ i ∈ T, p i)/N n d = B d H p := by
  rw [← sum_union hst,hU]
  have he : ∑ i, high (· ∈ H) p i = ∑ i ∈ H, p i := by
    conv_rhs => rw [← filter_univ_mem H,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ H <;> simp [high,hi]
  unfold B Vacancy.mass N
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem low_sum (r : Ready d β) (e : Equations G l p)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) :
    let w := high (· ∈ H) p
    (∑ i, low (· ∈ H) p i) ≤ 1.05*total G H w (trunc d β) +
      power d (-β)*graphExcess G H w (trunc d β) := by
  intro w
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hm : 0 ≤ trunc d β := rpow_nonneg (Nat.cast_nonneg _) _
  have hw := high_range (· ∈ H) e.range
  rw [← raw_trimmed G H w hm,← raw_excess G H w hm,← sum_boole,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  have hr : 0 ≤ raw G H w i := by
    unfold raw
    split
    · exact prod_nonneg (fun j _ => sub_nonneg.mpr ((hw j).2.trans (by norm_num)))
    · exact le_rfl
  split_ifs with h
  · rw [mul_one]
    exact ((low_range e.range (A:=(· ∈ H)) ha hd.le i).2).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (le_min hr hm)))
  · rw [min_eq_left (not_lt.mp h),mul_zero,add_zero]
    exact (e.low_bound r ha i).trans (mul_le_mul_of_nonneg_right e.bounded hr)

theorem low_mass (r : Ready d β) (e : Equations G l p) (hn : 0 < n)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (hc : Claim d β n G)
    (hh : (H.card:ℝ) ≤ 10*N n d*L d) (hb : (1+β/5)*L d ≤ B d H p) :
    0 ≤ M d H p ∧ M d H p ≤ 2.1*power d (-β/6)+power d (-β)*L d^2 := by
  have hw := high_range (· ∈ H) e.range
  have h₁ := (hc H _ hw (fun i hi => if_neg hi)).2.2 hh
    ((mul_le_mul_of_nonneg_right (show 1+β/6 ≤ 1+β/5 by linarith [r.pos])
      (by linarith [r.hL])).trans hb)
  have hd := r.hp
  have hp : 0 < (n:ℝ) := by positivity
  have hD : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  unfold M Vacancy.mass
  refine ⟨mul_nonneg (by positivity) (sum_nonneg (fun i _ =>
    (low_range e.range (A:=(· ∈ H)) ha hD.le i).1)),?_⟩
  refine (mul_le_mul_of_nonneg_left (low_sum r e ha) (by positivity : 0 ≤ (d:ℝ)/n)).trans ?_
  have he : (d:ℝ)/n*(power d (-β)*(L d^2*N n d)) = power d (-β)*L d^2 := by
    unfold N
    field_simp
    ring
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁.2 hD.le)
    (by positivity : 0 ≤ (d:ℝ)/n)
  rw [he] at h₂
  linarith only [h₁.1,h₂]

end
end Transition.Field
#print axioms Transition.Field.low_mass


