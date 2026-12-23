import Transition.GeometryVacancyFieldAverage
import Transition.GeometryVacancyFieldWeighted

namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {d n : ℕ} {β l : ℝ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

theorem weighted_site (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hl : 0 < l) (hl' : l ≤ 1.05) :
    s*z l s ≤ L d*s+1/d := by
  have hp : 0 < (d:ℝ) := by positivity
  have hq := sub_pos.mpr hs'
  have h₀ := log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hp) hs)
  rw [log_div (one_div_pos.mpr hp).ne' hs.ne',log_div one_ne_zero hp.ne',log_one] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ hs.le
  rw [mul_sub s _ 1,mul_div_cancel₀ _ hs.ne'] at h₁
  have h₂ : log (l*(1-s)) ≤ 0.05 := by
    linarith only [log_le_sub_one_of_pos (mul_pos hl hq),hl',
      mul_le_of_le_one_right hl.le (sub_le_self 1 hs.le)]
  rw [z,log_div (mul_pos hl hq).ne' hs.ne',L]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hs.le,hs]

theorem low_row_mass (r : Ready d β) (e : Equations G l p) (hn : 0 < n) (H : Finset (Fin n)) :
    let m := low (· ∈ H) p
    Vacancy.mass d (fun i => m i*row G m i) ≤ L d*M d H p+1 := by
  intro m
  have hp := r.hp
  have hn' : 0 < (n:ℝ) := by positivity
  have h (i : Fin n) : m i*row G m i ≤ L d*m i+1/d := by
    by_cases hi : i ∈ H
    · have he : m i = 0 := by simp [m,low,hi]
      rw [he,mul_zero,zero_mul,zero_add]
      positivity
    have he : m i = p i := by simp [m,low,hi]
    have hh : row G m i ≤ row G p i := by
      apply sum_le_sum
      intro j _
      unfold m low
      split
      · exact (e.sites j).1.le
      · exact le_rfl
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hh.trans (e.row_le i)) (e.sites i).1.le).trans
      (weighted_site r.hd (e.sites i).1 (by linarith [(e.range i).2]) e.activity e.bounded)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => h i))
    (by positivity : 0 ≤ (d:ℝ)/n)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold M Vacancy.mass m
  field_simp
  <;> ring

theorem low_mass_uniform (r : Ready d β) (e : Equations G l p) (hn : 0 < n)
    (hc : CriticalCut 1000 (tiny d β) d G) (ha : ∀ i ∉ H, p i ≤ power d (-β)) :
    M d H p ≤ 2*L d := by
  have hD : 0 ≤ power d (-β) := rpow_nonneg r.hp.le _
  have hr := low_range e.range (A:=(· ∈ H)) ha hD
  have h := scaled_cut r.hd hn hc hD _ _ hr hr
  have hh := (abs_le.mp h).1
  have he : power d (-β) = tiny d β*tiny d β := by
    unfold tiny power
    rw [← rpow_add r.hp]
    congr 1
    ring
  rw [he,mul_assoc (1000*L d) _ (tiny d β*tiny d β),inv_mul_cancel_left₀ r.ht.ne'] at hh
  let m := low (· ∈ H) p
  let X := M d H p
  change -(tiny d β*X*X+1000*L d*tiny d β*(X+X)) ≤
    Vacancy.mass d (fun i => m i*row G m i)-X*X at hh
  have hu : Vacancy.mass d (fun i => m i*row G m i) ≤ L d*X+1 := low_row_mass r e hn H
  change X ≤ 2*L d
  by_contra! hbad
  have hl : 0 < L d := by linarith [r.hL]
  have hx : 0 < X := by linarith
  linarith only [hh,hu,mul_le_mul_of_nonneg_right r.negligible (sq_nonneg X),
    mul_le_mul_of_nonneg_right r.negligible (mul_pos hl hx).le,
    mul_lt_mul_of_pos_right hbad hx,mul_lt_mul_of_pos_left hbad hl,
    (one_le_pow₀ r.hL : 1 ≤ L d^2)]
end
end Transition.Field
#print axioms Transition.Field.low_mass_uniform


