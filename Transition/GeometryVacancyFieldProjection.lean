import Transition.GeometryVacancyFieldApprox
import Transition.GeometryVacancyFieldMiddleSlack
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def project (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (i : Fin n) :=
  h (log l-z l (p i)-mismatch G l p i)

structure Supersolution (G : Graph n) (l : ℝ) (p : Fin n → ℝ) : Prop extends LocalData G l p where
  dominates : ∀ i, branch G p i ≤ z l (p i)

theorem z_logistic (hl : 0 < l) (a : ℝ) : z l (h a) = log l-a := by
  have h₀ : l*(1-h a)/h a = l/exp a := by
    unfold h
    field_simp
  rw [z,h₀,log_div hl.ne' (exp_pos _).ne',log_exp]

theorem logistic_z (hl : 0 < l) {a : ℝ} (hp : 0 < a) (hu : a < 1) :
    h (log l-z l a) = a := by
  have hq := sub_pos.mpr hu
  have he : exp (log l-z l a) = a/(1-a) := by
    rw [exp_sub,exp_log hl,z,exp_log (by positivity)]
    field_simp
    ring
  rw [h,he]
  field_simp


theorem phi_both {s t a b : ℝ} (_hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : s ≤ a) (hb : t ≤ b) (h : a+b < 1) :
    phi s t ≤ phi a b := by
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1-b/(1-a) := sub_pos.mpr ((div_lt_one h₁).mpr (by linarith))
  exact neg_le_neg (log_le_log h₂ (sub_le_sub_left
    ((div_le_div_of_nonneg_left ht h₁ (by linarith : 1-a ≤ 1-s)).trans
      (div_le_div_of_nonneg_right hb h₁.le)) _))

namespace LocalData
variable (e : LocalData G l p)
include e

theorem logistic (i : Fin n) : h (log l-z l (p i)) = p i :=
  logistic_z e.activity (e.sites i).1 (by linarith [(e.range i).2])

theorem projection (i : Fin n) :
    0 < project G l p i ∧ project G l p i ≤ p i ∧
    p i-project G l p i ≤ mismatch G l p i ∧
    z l (project G l p i) = z l (p i)+mismatch G l p i := by
  have h₀ : 0 ≤ mismatch G l p i := abs_nonneg _
  unfold project
  refine ⟨(h_bounds _).1,?_,?_,?_⟩
  · have h := logistic_shift (le_refl (0:ℝ)) (by linarith :
      log l-z l (p i)-mismatch G l p i-(log l-z l (p i)) ≤ 0)
    rwa [e.logistic,sub_nonpos] at h
  · have h := logistic_shift h₀ (by linarith :
      log l-z l (p i)-(log l-z l (p i)-mismatch G l p i) ≤ mismatch G l p i)
    rwa [e.logistic] at h
  · rw [z_logistic e.activity]
    ring

theorem projected : Supersolution G l (project G l p) := by
  have h₁ := e.projection
  refine ⟨⟨e.activity,e.bounded,fun i => ⟨(h₁ i).1,(h₁ i).2.1.trans (e.sites i).2⟩,
    fun i j hij => (add_le_add (h₁ i).2.1 (h₁ j).2.1).trans_lt (e.edges i j hij)⟩,?_⟩
  intro i
  rw [(h₁ i).2.2.2]
  have h₂ : branch G (project G l p) i ≤ branch G p i :=
    sum_le_sum fun j hj => phi_both (h₁ i).1.le (h₁ j).1.le (h₁ i).2.1 (h₁ j).2.1
      (e.edges i j (mem_filter.mp hj).2)
  unfold mismatch defect
  linarith only [h₂,neg_le_abs (z l (p i)-branch G p i)]

end LocalData
end
end Transition.Field
#print axioms Transition.Field.LocalData.projected

