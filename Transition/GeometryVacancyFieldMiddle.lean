import Transition.GeometryVacancyFieldLarge
import Transition.GeometryVacancyFieldDistance
import Transition.GeometryVacancyFieldLowMass

namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def Agreement (d : ℕ) (β : ℝ) (G : Graph n) (H : Finset (Fin n)) (l : ℝ) (p : Fin n → ℝ)
    (t : ℝ) :=
  let ρ := (d:ℝ)/n
  let R := exteriorVacancy G H p t
  let m := exteriorWeight H p
  let J := log (l*scaled ρ R/M d H p)
  0 < M d H p ∧ J ≤ M d H p+radius d β ∧
    M d H p^2-radius d β ≤ M d H p*J ∧
    scaled ρ (fun i => |comparison R m i-m i|) ≤ power d (-β/5)

theorem agreement [Nonempty (Outside H)] (w : Wide d β) (W : Window d β G H l p t)
    (h : 2*L d*t ≤ power d (-β)*scaled ((d:ℝ)/n) (exteriorVacancy G H p t)) :
    Agreement d β G H l p t := by
  obtain ⟨h₁,h₂,_⟩ := trial_estimates W h
  refine ⟨?_,h₁,h₂,trial_l1 w W h⟩
  rw [← weight_mass]
  have hρ := div_pos w.toReady.hp (Nat.cast_pos.mpr W.hn : (0:ℝ) < n)
  exact mul_pos hρ (sum_pos (fun i _ => (W.eqs.sites i.val).1) univ_nonempty)

theorem middle_agreement (w : Wide d β) (hn : 0 < n) (e : Equations G l p)
    (hc : CriticalCut 1000 (tiny d β) d G) (hv : Claim d β n G)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (hs : (H.card:ℝ) ≤ 10*N n d*L d)
    (hb : 0.985*L d ≤ B d H p) (hu : B d H p ≤ (1+β/5)*L d) :
    Agreement d β G H l p (trunc d β) ∧
    ∀ x, exterior d (log l) (B d H p) x → |M d H p-x| ≤ power d (-β/5) := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound le_rfl r.pos.le).2.1,r.negligible]) H hcap).1
  have h₀ := (hv H _ (high_range (· ∈ H) e.range) (fun i hi => if_neg hi)).2.1 hs
    ((by linarith : 0.984*L d ≤ 0.985*L d).trans hb)
    (hu.trans (mul_le_mul_of_nonneg_right (by linarith [r.pos]) hL.le))
  have W : Window d β G H l p (trunc d β) :=
    ⟨r,hn,e,hc,ha,low_mass_uniform r e hn hc ha,le_rfl,h₀.2.2.1⟩
  have hr : |scaled ((d:ℝ)/n) (exteriorVacancy G H p (trunc d β))/(d*exp (-B d H p))-1| ≤
      7*power d (-β/3) := by rw [vacancy_mass]; exact h₀.1
  have h := w.middle_test.trans
    (mul_le_mul_of_nonneg_left (r0_lower w hu hr) (rpow_nonneg r.hp.le _))
  exact ⟨agreement w W h,fun _ hx => trial_distance w W hu hx hr⟩

def MiddleProfile (C : ℝ) (d n : ℕ) (G : Graph n) :=
  let β := jointSmall C/10000
  ∀ s : ℝ, Scale d s → ∀ l : ℝ, ∀ p : Fin n → ℝ, Equations G l p →
  ∀ H : Finset (Fin n),
  (∀ i ∈ H, power d (-β)/2 ≤ p i) →
  (∀ i ∉ H, p i ≤ power d (-β)) →
  0.985*L d ≤ B d H p → B d H p ≤ (1+β/5)*L d →
    Agreement d β G H l p (trunc d β) ∧
    ∀ x, exterior d (log l) (B d H p) x → |M d H p-x| ≤ power d (-β/5)

theorem middle_profile_whp (hC : 1000 ≤ C) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun n G =>
      MiddleProfile C d n G ∧ LargeProfile C d n G ∧ Claim d (jointSmall C/10000) n G ∧
      CriticalCut 1000 (tiny d (jointSmall C/10000)) d G ∧ CriticalCuts 1000 d G ∧
      UniqueExpansion (jointSmall C/10000/100) d n G) := by
  obtain ⟨hβ,hβ',_⟩ := exponents (by linarith : 1 ≤ C)
  filter_upwards [joint_profile_events hC,wide_eventually hβ hβ'] with d h₁ w
  have ht := w.toReady.ht
  have ht' : tiny d (jointSmall C/10000) ≤ 1 := by linarith [w.toReady.negligible]
  refine whp_pair h₁ (critical_cut_whp w.toReady.hL w.toReady.hd ht ht') ?_
  rintro n hn G ⟨hp,hv,hw⟩ hc
  refine ⟨?_,hp,hv,hc,hw⟩
  intro s hs l p e H hin hout hb hu
  exact middle_agreement w (w.toReady.hd.trans hn) e hc hv hout
    ((hp s hs l p e H hin hout).1 hb).1 hb hu

end
end Transition.Field
#print axioms Transition.Field.middle_profile_whp
