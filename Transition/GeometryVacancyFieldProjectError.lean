import Transition.GeometryVacancyFieldProjection
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

theorem phi_projected_error {s t a b κ : ℝ} (ht : 0 ≤ t) (ha : s ≤ a) (hb : t ≤ b)
    (hκ : 0 < κ) (h : κ ≤ 1-a-b) :
    phi a b - phi s t ≤ ((a-s)+(b-t))/κ := by
  have ha₁ : 0 < 1-a := by linarith
  have hs₁ : 0 < 1-s := by linarith
  have ht₁ : 0 < 1-s-t := by linarith
  have hb₁ := hκ.trans_le h
  have h₁ := log_le_log ha₁ (show 1-a ≤ 1-s by linarith)
  have h₂ := log_le_sub_one_of_pos (div_pos ht₁ hb₁)
  rw [log_div ht₁.ne' hb₁.ne',show (1-s-t)/(1-a-b)-1=((a-s)+(b-t))/(1-a-b)
    by field_simp <;> ring] at h₂
  unfold phi
  rw [show 1-b/(1-a)=(1-a-b)/(1-a) by field_simp,
    show 1-t/(1-s)=(1-s-t)/(1-s) by field_simp,
    log_div hb₁.ne' ha₁.ne',log_div ht₁.ne' hs₁.ne']
  refine le_trans ?_ (div_le_div_of_nonneg_left (by linarith : 0 ≤ a-s+(b-t)) hκ h)
  linarith only [h₁,h₂]

theorem project_row (e : LocalData G l p) (hr : ∀ i, (G.neighborSet i).ncard = d)
    {κ : ℝ} (hκ : 0 < κ) (hc : ∀ i j, G.Adj i j → κ ≤ 1-p i-p j) (i : Fin n) :
    mismatch G l (project G l p) i ≤ 2*mismatch G l p i+
      (d*mismatch G l p i+row G (mismatch G l p) i)/κ := by
  have h₀ := e.projection
  have h₁ (j) (hj : j ∈ neighbors G i) : phi (p i) (p j) -
      phi (project G l p i) (project G l p j) ≤ (mismatch G l p i+mismatch G l p j)/κ :=
    (phi_projected_error (h₀ j).1.le (h₀ i).2.1 (h₀ j).2.1 hκ (hc i j (mem_filter.mp hj).2)).trans
      (div_le_div_of_nonneg_right (add_le_add (h₀ i).2.2.1 (h₀ j).2.2.1) hκ.le)
  have h₂ := sum_le_sum h₁
  rw [sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,row_size hr] at h₂
  have he : 0 ≤ defect G l (project G l p) i := sub_nonneg.mpr (e.projected.dominates i)
  rw [mismatch,abs_of_nonneg he,defect,(h₀ i).2.2.2]
  have hh : z l (p i)-branch G p i ≤ mismatch G l p i := le_abs_self _
  unfold branch at hh ⊢
  unfold row
  linarith only [hh,h₂]

theorem row_total (hr : ∀ i, (G.neighborSet i).ncard = d) (q : Fin n → ℝ) :
    ∑ i, row G q i = d*(∑ i, q i) := by
  unfold row neighbors
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [G.adj_comm _ i,← sum_filter,sum_const,nsmul_eq_mul]
  rw [← row_size hr i]
  rfl

theorem project_error (e : LocalData G l p) (hr : ∀ i, (G.neighborSet i).ncard = d)
    {κ : ℝ} (hκ : 0 < κ) (hc : ∀ i j, G.Adj i j → κ ≤ 1-p i-p j) :
    totalMismatch G l (project G l p) ≤ (2+2*d/κ)*totalMismatch G l p := by
  refine (sum_le_sum (s:=univ) fun i _ => project_row e hr hκ hc i).trans_eq ?_
  rw [sum_add_distrib,← sum_div,sum_add_distrib,← mul_sum,← mul_sum,row_total hr]
  unfold totalMismatch
  ring
end
end Transition.Field
#print axioms Transition.Field.project_error
