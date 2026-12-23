import Transition.GeometryVacancyFieldSuperScale
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

namespace Supersolution
variable {t : ℝ}

structure Window (d : ℕ) (β : ℝ) (G : Graph n) (H : Finset (Fin n)) (l : ℝ)
    (p : Fin n → ℝ) (t : ℝ) : Prop where
  ready : Ready d β
  hn : 0 < n
  eqs : Supersolution G l p
  err : (d:ℝ)/n*totalMismatch G l p ≤ 1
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
  have h₁ := clipped_scale W.ready W.hn W.eqs W.err W.cut W.lows W.lowmass W.clip W.except x hx hz hx'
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

theorem trial_l1 [Nonempty (Outside H)] (w : Wide d β) (W : Window d β G H l p t)
    (h : 2*L d*t ≤ power d (-β)*scaled ((d:ℝ)/n) (exteriorVacancy G H p t)) :
    let R := exteriorVacancy G H p t
    let m := exteriorWeight H p
    scaled ((d:ℝ)/n) (fun i => |comparison R m i-m i|) ≤ power d (-β/5) := by
  intro R m
  have hh := (trial_estimates W h).2.2.trans (w.l1_error W.lowmass)
  exact le_of_sq_le_sq hh (rpow_nonneg w.toReady.hp.le _)

theorem trial_distance [Nonempty (Outside H)] (w : Wide d β) (W : Window d β G H l p (trunc d β))
    (hb : B d H p ≤ (1+β/5)*L d) {x : ℝ} (hx : exterior d (log l) (B d H p) x)
    (hr : |scaled ((d:ℝ)/n) (exteriorVacancy G H p (trunc d β))/(d*exp (-B d H p))-1| ≤
      7*power d (-β/3)) : |M d H p-x| ≤ power d (-β/5) := by
  have h₀ := r0_lower w hb hr
  have h₁ := w.middle_test.trans (mul_le_mul_of_nonneg_left h₀ (rpow_nonneg w.toReady.hp.le _))
  obtain ⟨h₂,h₃,_⟩ := trial_estimates W h₁
  have hρ := div_pos w.toReady.hp (Nat.cast_pos.mpr W.hn : (0:ℝ) < n)
  have hm : 0 < M d H p := by
    rw [← weight_mass]
    exact mul_pos hρ (sum_pos (fun i _ => (W.eqs.sites i.val).1) univ_nonempty)
  have hd := w.toReady.hp
  exact exterior_distance w W.eqs.activity hm W.lowmass
    ((by unfold power; positivity : 0 < power d (-β/5)/2).trans_le h₀) hx hr h₂ h₃

theorem agreement [Nonempty (Outside H)] (w : Wide d β) (W : Window d β G H l p t)
    (h : 2*L d*t ≤ power d (-β)*scaled ((d:ℝ)/n) (exteriorVacancy G H p t)) :
    Agreement d β G H l p t := by
  obtain ⟨h₁,h₂,_⟩ := trial_estimates W h
  refine ⟨?_,h₁,h₂,trial_l1 w W h⟩
  rw [← weight_mass]
  have hρ := div_pos w.toReady.hp (Nat.cast_pos.mpr W.hn : (0:ℝ) < n)
  exact mul_pos hρ (sum_pos (fun i _ => (W.eqs.sites i.val).1) univ_nonempty)

end Supersolution
end
end Transition.Field
#print axioms Transition.Field.Supersolution.agreement
#print axioms Transition.Field.Supersolution.trial_distance
