import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def ratio (d : ℕ) (β : ℝ) := power d (-(β/500))
def gamma (d : ℕ) (β : ℝ) := power d (-β/4)
def cost (d : ℕ) (β : ℝ) := 300*L d*power d (β/500)
def soloError (d : ℕ) (β : ℝ) := 8*power d (-(β/1000))

theorem solo_budget (w : Wide d β) :
    2*ratio d β*L d+4*y d β*cost d β+
      1000*L d*(gamma d β)⁻¹*(4*power d (-β)+2*cost d β/d) ≤ soloError d β := by
  have r := w.toReady
  have hL : L d ≤ L d^2 := by nlinarith [r.hL]
  have hp (a : ℝ) : 0 ≤ power d a := rpow_nonneg r.hp.le _
  have h₁ := w.budget (show -(β/500)+β/1000 ≤ -(β/1000) by linarith)
  have h₂ := w.budget (show -(β/100)+β/500+β/1000 ≤ -(β/1000) by linarith [r.pos])
  have h₃ := w.budget (show β/4+-β+β/1000 ≤ -(β/1000) by linarith [r.pos])
  have h₄ := w.budget (show β/4+β/500-1+β/1000 ≤ -(β/1000) by linarith [r.small])
  have h₅ (a : ℝ) := mul_le_mul_of_nonneg_right hL (hp a)
  have he (a b : ℝ) : power d (a+b) = power d a*power d b := rpow_add r.hp _ _
  rw [he] at h₂ h₃
  rw [show power d (β/4+β/500-1) = power d (β/4)*power d (β/500)/(d:ℝ) by
    unfold power; rw [rpow_sub r.hp,rpow_add r.hp,rpow_one]] at h₄
  have hh := h₅ (-(β/100)+β/500)
  have hh' := h₅ (β/4+-β)
  rw [he] at hh hh'
  have hg : (gamma d β)⁻¹ = power d (β/4) := by
    unfold gamma power
    rw [neg_div,rpow_neg r.hp.le,inv_inv]
  rw [hg,ratio,cost,y,soloError]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ hh hh' h₅ ⊢
  have hq := hp (-(β/1000))
  simp only [div_eq_mul_inv] at hq
  linarith only [h₁,h₂,h₃,h₄,h₅ (-(β*500⁻¹)),hh,hh',hq]

theorem cost_bound (r : Ready d β) :
    (1+2/ratio d β)*(100*L d) ≤ cost d β := by
  have h₁ : 1 ≤ power d (β/500) := one_le_rpow r.one (by linarith [r.pos])
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by linarith [r.hL] : 0 ≤ L d)
  rw [ratio,show power d (-(β/500)) = (power d (β/500))⁻¹ from rpow_neg r.hp.le _,
    div_inv_eq_mul,cost]
  linarith only [h₂]
end
end Transition.Field
#print axioms Transition.Field.solo_budget
#print axioms Transition.Field.cost_bound

