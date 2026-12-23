import Transition.GeometryVacancyFieldBandNear
import Transition.GeometryVacancyFieldBandFar
import Transition.GeometryVacancyFieldBandSum
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {u v : Fin n → ℝ} {γ K : ℝ}

theorem centered_error (hL : 0 ≤ L d) (hK : 0 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1)
    (hc : CriticalCut 1000 γ d G) (c : Control u v K) :
    -(∑ i, u i*row G u i) ≤
      15*fee d γ K v*(∑ i, price u v i)+2*(∑ i, farFee d G γ u v i) := by
  have hv : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => (c.wt i).1
  have hN : 0 ≤ N n d := by unfold N; positivity
  have hf : 0 ≤ fee d γ K v := by unfold fee; positivity
  have ha (i) : 0 ≤ 5*fee d γ K v*price u v i :=
    mul_nonneg (by positivity) (c.price_pos i)
  have hb (i) : 0 ≤ farFee d G γ u v i := mul_nonneg
    (mul_nonneg hγ.le (c.price_pos i))
    (add_nonneg (sum_nonneg fun j _ => (c.wt j).1) (div_nonneg hv hN))
  have h := band_total hγ hγ' (center_symm d G u) ha hb (fun i => (c.size_bounds i).1)
    (near_band hL hK hγ hc c) (far_band d G hγ c) univ (by norm_num : (0:ℝ) ≤ 2)
      (fun i _ => (c.size_bounds i).2)
  have he (i) : ∑ j, adjacencyEntry G i j*u j = row G u i := by
    simp only [adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,row,neighbors]
  simp only [center_form,he] at h
  rw [← mul_sum,← mul_sum] at h
  have hn := sum_nonneg (s:=band (size u v) γ 2 univ) fun i _ => ha i
  rw [← mul_sum] at hn
  have hh : 0 ≤ (∑ i, u i)^2/N n d := by positivity
  linarith only [h,hn,hh,neg_le_abs ((∑ i, u i*row G u i)-(∑ i, u i)^2/N n d)]

end
end Transition.Field
#print axioms Transition.Field.centered_error
