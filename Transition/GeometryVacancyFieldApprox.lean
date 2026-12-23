import Transition.GeometryVacancyFieldBandCharge
import Transition.GeometryVacancyFieldSoloTail
import Transition.GeometryVacancyFieldReferenceBounds
import Transition.GeometryVacancyFieldRadial
import Transition.GeometryVacancyFieldDeviations
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

/-- Pointwise bounds only. No branch equations are assumed here. -/
structure LocalData (G : Graph n) (l : ℝ) (p : Fin n → ℝ) : Prop where
  activity : 0 < l
  bounded : l ≤ 1.05
  sites : ∀ i, 0 < p i ∧ p i ≤ l/(1+l)
  edges : ∀ i j, G.Adj i j → p i+p j < 1

def mismatch (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (i : Fin n) := |defect G l p i|
def totalMismatch (G : Graph n) (l : ℝ) (p : Fin n → ℝ) := ∑ i, mismatch G l p i

namespace LocalData
variable (e : LocalData G l p)
include e

theorem range (i : Fin n) : 0 < p i ∧ p i ≤ 0.514 := by
  have hl := e.activity
  exact ⟨(e.sites i).1,(e.sites i).2.trans ((div_le_iff₀ (by positivity)).mpr
    (by linarith [e.bounded]))⟩

theorem row_le (i : Fin n) : row G p i ≤ z l (p i)+mismatch G l p i := by
  have h₀ : row G p i ≤ branch G p i :=
    branch_bound _ e.range (e.sites i).1 (fun j hj => e.edges i j (mem_filter.mp hj).2)
  unfold mismatch defect
  linarith only [h₀,neg_le_abs (z l (p i)-branch G p i)]

theorem low_row (r : Ready d β) (H : Finset (Fin n)) (i : Fin n) :
    let m := low (· ∈ H) p
    m i*row G m i ≤ L d*m i+1/d+mismatch G l p i := by
  intro m
  have h₀ : 0 ≤ mismatch G l p i := abs_nonneg _
  by_cases hi : i ∈ H
  · simp only [m,low,if_pos hi,zero_mul,mul_zero,zero_add]
    exact add_nonneg (by positivity) h₀
  have he : m i = p i := by simp [m,low,hi]
  have hh : row G m i ≤ row G p i := by
    refine sum_le_sum fun j _ => ?_
    unfold m low
    split
    · exact (e.sites j).1.le
    · exact le_rfl
  rw [he]
  obtain ⟨hp,hq⟩ := e.range i
  linarith only [mul_le_mul_of_nonneg_left (hh.trans (e.row_le i)) hp.le,
    weighted_site r.hd hp (by linarith) e.activity e.bounded,
    mul_le_mul_of_nonneg_right (hq.trans (by norm_num : (0.514:ℝ) ≤ 1)) h₀]

theorem low_average (r : Ready d β) (hn : 0 < n) (H : Finset (Fin n)) :
    let m := low (· ∈ H) p
    Vacancy.mass d (fun i => m i*row G m i) ≤ L d*M d H p+1+
      (d:ℝ)/n*totalMismatch G l p := by
  intro m
  have hp := r.hp
  have hn' : 0 < (n:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => e.low_row r H i))
    (by positivity : 0 ≤ (d:ℝ)/n)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold M Vacancy.mass totalMismatch
  field_simp
  <;> ring

end LocalData
end
end Transition.Field
#print axioms Transition.Field.LocalData.low_average

