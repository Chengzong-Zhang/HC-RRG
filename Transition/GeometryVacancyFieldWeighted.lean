import Transition.GeometryVacancyFieldSites
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {β : ℝ}

theorem scaled_cut {t K : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hc : CriticalCut 1000 t d G) (hK : 0 ≤ K)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ K) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ K) :
    |Vacancy.mass d (fun i => x i*row G y i) - Vacancy.mass d x*Vacancy.mass d y| ≤
      t*Vacancy.mass d x*Vacancy.mass d y+1000*L d*t⁻¹*K*(Vacancy.mass d x+Vacancy.mass d y) := by
  have h := critical_weighted hc univ hK x y (fun i _ => hx i) (fun i _ => hy i)
  have he (i : Fin n) : ∑ j, adjacencyEntry G i j*y j = row G y i := by
    simp only [adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,row,neighbors]
  simp only [he] at h
  have hn' : 0 ≤ (d:ℝ)/n := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h hn').trans_eq ?_)
  · rw [← abs_of_nonneg hn',← abs_mul]
    simp only [N,Vacancy.mass,div_eq_mul_inv,mul_inv_rev,inv_inv]
    congr 1
    ring
  · simp only [N,Vacancy.mass,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

theorem weighted_error (r : Ready d β) (hn : 0 < n)
    (hc : CriticalCut 1000 (tiny d β) d G)
    (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ power d (-β))
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ power d (-β))
    (hx' : Vacancy.mass d x ≤ 2*L d) (hy' : Vacancy.mass d y ≤ 2*L d) :
    |Vacancy.mass d (fun i => x i*row G y i) - Vacancy.mass d x*Vacancy.mass d y| ≤ 4004*tiny d β*L d^2 := by
  have h := scaled_cut r.hd hn hc (by unfold power; positivity) x y hx hy
  have ht := r.ht
  have hl : 0 < L d := by linarith [r.hL]
  have he : power d (-β) = tiny d β*tiny d β := by
    unfold tiny power
    rw [← rpow_add r.hp]
    congr 1
    ring
  rw [he,mul_assoc (1000*L d) _ (tiny d β*tiny d β),inv_mul_cancel_left₀ ht.ne'] at h
  refine h.trans ?_
  have hm : 0 ≤ Vacancy.mass d y := mul_nonneg (by positivity)
    (sum_nonneg (fun i _ => (hy i).1))
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul hx' hy' hm (by positivity)) ht.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hx' hy') (mul_pos ht hl).le
  linarith only [h₁,h₂]
end
end Transition.Field
#print axioms Transition.Field.weighted_error

