import Transition.GeometryVacancyFineSize
import Transition.GeometryVacancyFieldSuperEarly
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}

def β : ℝ := 0.000000001
def a₀ : ℝ := 0.000000000001
def K : ℝ := 2000000000000000000000000

theorem edge (e : Supersolution G l p) {i j : Fin n} (h : G.Adj i j) :
    p i ≤ l/(1+l)*(1-p j) := by
  have h₁ : phi (p i) (p j) ≤ z l (p i) := by
    refine le_trans ?_ (e.dominates i)
    exact single_le_sum (f:=fun j => phi (p i) (p j)) (fun k hk =>
      (e.sites k).1.le.trans (phi_lower (e.sites i).1.le (e.sites k).1.le
        (e.edges i k (mem_filter.mp hk).2))) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hp := (e.sites i).1
  have hl := e.activity
  have hs : 0 < 1-p i := by linarith [(e.range i).2]
  have hv : 0 < 1-p j/(1-p i) := sub_pos.mpr ((div_lt_one hs).mpr (by linarith [e.edges i j h]))
  rw [phi,z,← log_inv] at h₁
  have h₂ := (log_le_log_iff (inv_pos.mpr hv) (by positivity)).mp h₁
  rw [← one_div,div_le_div_iff₀ hv hp,one_mul,
    show l*(1-p i)*(1-p j/(1-p i)) = l*(1-p i-p j) by field_simp; ring] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h₂]

theorem row_lower (e : Supersolution G l p) {a : ℝ} (h : ∀ j ∈ S, a ≤ p j) (i : Fin n) :
    a*(∑ j ∈ S, adjacencyEntry G i j) ≤ row G p i := by
  rw [mul_sum]
  have he : row G p i = ∑ j, adjacencyEntry G i j*p j := by
    simp only [row,neighbors,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [he]
  refine (sum_le_sum (g:=fun j => adjacencyEntry G i j*p j) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro j hj
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h j hj) (by unfold adjacencyEntry; split <;> norm_num)
  · intro j _ _
    unfold adjacencyEntry
    split <;> simp [(e.sites j).1.le]

theorem row_high (r : Ready d β) (hL : 1000000000000 ≤ L d) (e : Supersolution G l p)
    {i : Fin n} (hi : power d (-β)/2 ≤ p i) :
    row G p i ≤ 0.00000000105*L d := by
  have h := Supersolution.early_row (H:=∅) r e hi
  rw [show low (fun i : Fin n => i ∈ (∅ : Finset (Fin n))) p = p from funext (fun i => by simp [low])] at h
  unfold β at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2.1)]

theorem large_deg (e : Supersolution G l p) (h : ∀ i ∈ S, a₀ ≤ p i)
    (i) (hi : i ∈ S) : (∑ j ∈ S, adjacencyEntry G i j) ≤ K := by
  have hh := (row_lower e h i).trans (e.row_le i)
  have hp := (e.sites i).1
  have hl := e.activity
  have hs : 0 < 1-p i := by linarith [(e.range i).2]
  have he := h i hi
  unfold a₀ at he hh
  have hv : l*(1-p i)/p i ≤ 2000000000000 := by
    rw [div_le_iff₀ hp]
    linarith only [he,e.bounded,mul_pos hl hp]
  unfold z at hh
  unfold K
  linarith only [hh,hv,log_le_sub_one_of_pos (div_pos (mul_pos hl hs) hp)]

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.edge
#print axioms Transition.Field.Fine.large_deg


