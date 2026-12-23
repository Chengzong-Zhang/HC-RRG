import Transition.GeometryVacancyFieldScore
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ} {β l t : ℝ}

def radius (d : ℕ) (β : ℝ) := 4104*tiny d β*L d^2

theorem trial_bounds [Nonempty (Outside H)] (W : Window d β G H l p t)
    (h : 2*L d*t ≤ power d (-β)*scaled ((d:ℝ)/n) (exteriorVacancy G H p t)) :
    let R := exteriorVacancy G H p t
    let m := exteriorWeight H p
    let q := trial ((d:ℝ)/n) R
    let u := comparison R m
    (∀ i, 0 ≤ q i ∧ q i ≤ power d (-β)) ∧ (∀ i, 0 ≤ u i ∧ u i ≤ power d (-β)) := by
  intro R m q u
  have hρ : 0 < (d:ℝ)/n := div_pos W.ready.hp (Nat.cast_pos.mpr W.hn)
  have hL := W.ready.hL
  have hm (i : Outside H) : 0 < m i := (W.eqs.sites i.val).1
  have hR : ∀ i, 0 < R i := vacancy_pos W.ready W.eqs W.lows W.clip
  have h₀ : 0 < scaled ((d:ℝ)/n) R := mul_pos hρ (sum_pos (fun i _ => hR i) univ_nonempty)
  have h₁ (i) : 0 ≤ q i := div_nonneg (hR i).le h₀.le
  have h₂ (i) : 2*L d*q i ≤ power d (-β) := by
    unfold q trial
    rw [← mul_div_assoc,div_le_iff₀ h₀]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith : 0 ≤ 2*L d)).trans h
  refine ⟨fun i => ⟨h₁ i,(le_mul_of_one_le_left (h₁ i) (by linarith)).trans (h₂ i)⟩,
    fun i => ⟨(comparison_pos R m hR hm i).le,?_⟩⟩
  unfold u
  rw [comparison_trial R m hρ]
  exact (mul_le_mul_of_nonneg_right
    ((weight_mass p).le.trans W.lowmass) (h₁ i)).trans (h₂ i)

theorem trial_estimates [Nonempty (Outside H)] (W : Window d β G H l p t)
    (h : 2*L d*t ≤ power d (-β)*scaled ((d:ℝ)/n) (exteriorVacancy G H p t)) :
    let ρ := (d:ℝ)/n
    let R := exteriorVacancy G H p t
    let m := exteriorWeight H p
    let J := log (l*scaled ρ R/M d H p)
    J ≤ M d H p+radius d β ∧
    M d H p^2-radius d β ≤ M d H p*J ∧
    (scaled ρ (fun i => |comparison R m i-m i|))^2 ≤ 2*M d H p*radius d β := by
  intro ρ R m J
  have hρ : 0 < ρ := div_pos W.ready.hp (Nat.cast_pos.mpr W.hn)
  have hm (i : Outside H) : 0 < m i := (W.eqs.sites i.val).1
  have hR : ∀ i, 0 < R i := vacancy_pos W.ready W.eqs W.lows W.clip
  obtain ⟨h₁,h₂⟩ := trial_bounds W h
  have h₃ : ∀ i, 0 ≤ m i ∧ m i ≤ power d (-β) := fun i => ⟨(hm i).le,W.lows _ i.property⟩
  have he : scaled ρ m = M d H p := weight_mass _
  have hf : scaled ρ (comparison R m) = M d H p := by
    rw [← he,scaled,scaled,comparison_sum R m hR]
  have hg := trial_mass R hR hρ
  have ha := (abs_le.mp (outside_error W _ h₁
    (hg.le.trans (by linarith [W.ready.hL])))).2
  have hb := (abs_le.mp (outside_error W _ h₂ (hf.le.trans W.lowmass))).2
  have hc := (abs_le.mp (outside_error W _ h₃ (he.le.trans W.lowmass))).1
  change scaled ρ (fun i => trial ρ R i*score G H l p t i)-scaled ρ (trial ρ R)*M d H p ≤ _ at ha
  change scaled ρ (fun i => comparison R m i*score G H l p t i)-scaled ρ (comparison R m)*M d H p ≤ _ at hb
  change _ ≤ scaled ρ (fun i => m i*score G H l p t i)-scaled ρ m*M d H p at hc
  rw [hg,one_mul] at ha
  rw [hf] at hb
  rw [he] at hc
  have hh := jensen_and_l1 R m hR hm W.eqs.activity hρ (ε:=radius d β)
  dsimp only at hh
  rw [he] at hh
  apply hh
  · change scaled ρ (fun i => trial ρ R i*score G H l p t i) ≤ _
    unfold radius
    linarith only [ha]
  · change scaled ρ (fun i => comparison R m i*score G H l p t i) ≤ _
    unfold radius
    linarith only [hb]
  · change _ ≤ scaled ρ (fun i => m i*score G H l p t i)
    unfold radius
    linarith only [hc]

end
end Transition.Field
#print axioms Transition.Field.trial_estimates
