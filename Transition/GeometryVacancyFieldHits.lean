import Transition.GeometryVacancyFieldDistance

namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {d n : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {p : Fin n → ℝ}
variable {I : Type} [Fintype I]

def hitMass (G : Graph n) (Y : Finset (Fin n)) (m : Fin n → ℝ) :=
  ∑ i, if 0 < degreeInto G Y i then m i else 0

theorem row_symm (G : Graph n) (Y : Finset (Fin n)) (m : Fin n → ℝ) :
    (∑ j ∈ Y, row G m j) = ∑ i, (degreeInto G Y i:ℝ)*m i := by
  unfold row neighbors
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [G.adj_comm _ i,← sum_filter,sum_const,nsmul_eq_mul,degreeInto]

theorem hit_mass_bound (G : Graph n) (Y : Finset (Fin n)) {m : Fin n → ℝ}
    (hm : ∀ i, 0 ≤ m i) : hitMass G Y m ≤ ∑ j ∈ Y, row G m j := by
  rw [row_symm]
  refine sum_le_sum (fun i _ => ?_)
  split
  next h => exact le_mul_of_one_le_left (hm i) (by exact_mod_cast h)
  next => exact mul_nonneg (Nat.cast_nonneg _) (hm i)

theorem hit_low (G : Graph n) (H Y : Finset (Fin n)) (p : Fin n → ℝ) :
    hitMass G Y (low (· ∈ H) p) =
      ∑ i : Outside H, if 0 < degreeInto G Y i.val then exteriorWeight H p i else 0 := by
  have hh := outside_sum H (fun i => if 0 < degreeInto G Y i then p i else 0)
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ H <;> simp [low,hi]

theorem trial_hit {r m : I → ℝ} [Nonempty I] (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i)
    (Y : I → Prop) [DecidablePred Y] {ρ γ : ℝ} (hρ : 0 < ρ)
    (hg : γ*(∑ i, r i) ≤ ∑ i, if Y i then r i else 0) :
    γ*scaled ρ m - scaled ρ (fun i => |comparison r m i-m i|) ≤
      ρ*∑ i, if Y i then m i else 0 := by
  have h₀ := sum_pos (s:=univ) (fun i _ => hm i) univ_nonempty
  have h₁ := sum_pos (s:=univ) (fun i _ => hr i) univ_nonempty
  let a := (∑ i, m i)/(∑ i, r i)
  have ha : 0 ≤ a := (div_pos h₀ h₁).le
  have he : a*(∑ i, r i) = ∑ i, m i := div_mul_cancel₀ _ h₁.ne'
  have h₂ : γ*∑ i, m i ≤ ∑ i, if Y i then comparison r m i else 0 := by
    have hh := mul_le_mul_of_nonneg_left hg ha
    rw [mul_left_comm,he] at hh
    conv_rhs at hh => rw [mul_sum]
    refine hh.trans_eq (sum_congr rfl (fun i _ => ?_))
    split
    · rfl
    · rw [mul_zero]
  have h₃ (i : I) : (if Y i then comparison r m i else 0)-|comparison r m i-m i| ≤
      if Y i then m i else 0 := by
    split
    · linarith only [le_abs_self (comparison r m i-m i)]
    · linarith only [abs_nonneg (comparison r m i-m i)]
  have hh := sum_le_sum (s:=univ) (fun i _ => h₃ i)
  rw [sum_sub_distrib] at hh
  unfold scaled
  linarith only [mul_le_mul_of_nonneg_left hh hρ.le,mul_le_mul_of_nonneg_left h₂ hρ.le]

theorem actual_hit [Nonempty (Outside H)] {t γ E : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hp : ∀ i, 0 < p i)
    (hr : ∀ i, 0 < exteriorVacancy G H p t i)
    (hh : γ*total G H (high (· ∈ H) p) t ≤ tested G H Y (high (· ∈ H) p) t)
    (he : scaled ((d:ℝ)/n) (fun i => |comparison (exteriorVacancy G H p t) (exteriorWeight H p) i-
      exteriorWeight H p i|) ≤ E) :
    γ*M d H p-E ≤ (d:ℝ)/n*(∑ j ∈ Y, row G (low (· ∈ H) p) j) := by
  have hρ : 0 < (d:ℝ)/n := by positivity
  have h₁ : ∀ i, 0 ≤ low (· ∈ H) p i := by
    intro i
    unfold low
    split
    · exact le_rfl
    · exact (hp _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_mass_bound G Y h₁) hρ.le)
  rw [hit_low,← weight_mass]
  refine le_trans (sub_le_sub le_rfl he) (trial_hit (m:=exteriorWeight H p) (γ:=γ) hr (fun i => hp i.val)
    (fun i => 0 < degreeInto G Y i.val) hρ ?_)
  unfold total tested at hh
  have h₀ (i : Outside H) : exteriorVacancy G H p t i =
      min (vertexVacancy G (high (· ∈ H) p) i.val) t := by
    simp only [exteriorVacancy,raw,if_pos i.property,vertexVacancy]
  simp only [h₀]
  exact hh
end
end Transition.Field
#print axioms Transition.Field.actual_hit

