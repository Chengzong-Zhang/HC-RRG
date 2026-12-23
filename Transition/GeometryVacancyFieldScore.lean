import Transition.GeometryVacancyFieldScale
import Transition.GeometryVacancyFieldOutside
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ} {β l t : ℝ}

structure Window (d : ℕ) (β : ℝ) (G : Graph n) (H : Finset (Fin n)) (l : ℝ)
    (p : Fin n → ℝ) (t : ℝ) : Prop where
  ready : Ready d β
  hn : 0 < n
  eqs : Equations G l p
  cut : CriticalCut 1000 (tiny d β) d G
  lows : ∀ i ∉ H, p i ≤ power d (-β)
  lowmass : M d H p ≤ 2*L d
  clip : trunc d β ≤ t
  except : (graphExcess G H (high (· ∈ H) p) t:ℝ) ≤ L d^2*N n d

theorem test_error (W : Window d β G H l p t)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ power d (-β)) (hz : ∀ i ∈ H, x i = 0)
    (hx' : Vacancy.mass d x ≤ 2*L d) :
    |Vacancy.mass d (fun i => x i*clippedLog G H l p t i)-Vacancy.mass d x*M d H p| ≤
      4104*tiny d β*L d^2 := by
  have h₁ := clipped_scale W.ready W.hn W.eqs W.cut W.lows W.lowmass W.clip W.except x hx hz hx'
  have h₂ := weighted_error W.ready W.hn W.cut x _ hx
    (low_range W.eqs.range (A:=(· ∈ H)) W.lows (rpow_nonneg (Nat.cast_nonneg d) _))
    hx' W.lowmass
  let z := clippedLog G H l p t
  let a := row G (low (· ∈ H) p)
  have h₃ : |Vacancy.mass d (fun i => x i*z i)-Vacancy.mass d (fun i => x i*a i)| ≤
      Vacancy.mass d (fun i => x i*|z i-a i|) := by
    unfold Vacancy.mass
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/n),← sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply sum_congr rfl
    intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hx i).1]
  refine (abs_sub_le _ (Vacancy.mass d (fun i => x i*a i)) _).trans ?_
  exact (add_le_add (h₃.trans h₁) h₂).trans_eq (by ring)

def score (G : Graph n) (H : Finset (Fin n)) (l : ℝ) (p : Fin n → ℝ) (t : ℝ)
    (i : Outside H) := log (l*exteriorVacancy G H p t i/exteriorWeight H p i)

theorem outside_error (W : Window d β G H l p t) (x : Outside H → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ power d (-β))
    (hx' : scaled ((d:ℝ)/n) x ≤ 2*L d) :
    |scaled ((d:ℝ)/n) (fun i => x i*score G H l p t i) -
      scaled ((d:ℝ)/n) x*M d H p| ≤ 4104*tiny d β*L d^2 := by
  have h := test_error W (extend H x) (trial_bound x
    (rpow_nonneg (Nat.cast_nonneg d) _) hx) (extend_zero x)
    ((extend_mass x).le.trans hx')
  rw [extend_mass,Vacancy.mass,extend_sum] at h
  exact h

end
end Transition.Field
#print axioms Transition.Field.outside_error
