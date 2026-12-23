import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {K γ p₀ τ : ℝ} {q w u : Fin n → ℝ}

theorem marked_cut (hc : CriticalCut 1000 γ d G) (U : Finset (Fin n))
    (hK : 0 < K) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ K) :
    (∑ i ∈ U, row G q i) ≤ (1+γ)*U.card*(∑ i, q i)/N n d+
      1000*L d*γ⁻¹*(K*U.card+∑ i, q i) := by
  let x := fun i => if i ∈ U then K else 0
  have hx (i : Fin n) : 0 ≤ x i ∧ x i ≤ K := by unfold x; split <;> simp [hK.le]
  have h := (abs_le.mp (critical_weighted hc univ hK.le x q (fun i _ => hx i)
    (fun i _ => hq i))).2
  have he (i : Fin n) : ∑ j, adjacencyEntry G i j*q j = row G q i := by
    simp only [adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,row,neighbors]
  have hU : univ.filter (· ∈ U) = U := by ext; simp
  simp only [he,x,ite_mul,zero_mul,← sum_filter,hU,sum_const,nsmul_eq_mul,← mul_sum] at h
  apply le_of_mul_le_mul_left _ hK
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem row_size (hr : ∀ i, (G.neighborSet i).ncard = d) (i : Fin n) :
    (neighbors G i).card = d := by
  have h : (↑(neighbors G i) : Set (Fin n)) = G.neighborSet i := by
    ext j
    simp [neighbors]
  rw [← Set.ncard_coe_Finset,h,hr]

def trim (τ p₀ : ℝ) (u : Fin n → ℝ) (i : Fin n) :=
  if τ*p₀ < |u i| then |u i| else 0

theorem trim_energy (hτ : 0 < τ) (hp : 0 ≤ p₀)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ |u i|+2*p₀)
    (hu : ∀ i, |u i| ≤ 2*w i) :
    ∑ i, trim τ p₀ u i ≤ (1+2/τ)*∑ i, u i^2/w i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h₀ := (hw i).1
  unfold trim
  split
  next h =>
    have h₁ : 0 < w i := by linarith only [hu i,h,mul_nonneg hτ.le hp]
    have h₂ : w i ≤ (1+2/τ)*|u i| := by
      apply le_of_mul_le_mul_left _ hτ
      rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hτ.ne']
      linarith only [mul_le_mul_of_nonneg_left (hw i).2 hτ.le,h]
    rw [← mul_div_assoc,le_div_iff₀ h₁,mul_comm,← sq_abs,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  next => positivity

theorem trim_row (hr : ∀ i, (G.neighborSet i).ncard = d)
    (hτ : 0 ≤ τ) (hp : 0 ≤ p₀) (u : Fin n → ℝ) (U : Finset (Fin n)) :
    ∑ i ∈ U, |row G u i| ≤ (U.card:ℝ)*(d*(τ*p₀)) + ∑ i ∈ U, row G (trim τ p₀ u) i := by
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold row
  rw [← row_size hr i,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => ?_))
  unfold trim
  split
  · exact le_add_of_nonneg_left (mul_nonneg hτ hp)
  next h => simpa only [add_zero] using not_lt.mp h
end
end Transition.Field
#print axioms Transition.Field.marked_cut
#print axioms Transition.Field.trim_energy
#print axioms Transition.Field.trim_row
