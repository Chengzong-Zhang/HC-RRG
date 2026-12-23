import Transition.GeometryVacancyFineStrong
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}

def SaturationEvent (d n : ℕ) (G : Graph n) :=
  ∀ l p, Supersolution G l p → 0.4995 ≤ l/(1+l) → l/(1+l) ≤ 0.5001 →
    ∀ H : Finset (Fin n),
      (∀ i ∈ H, power d (-β)/2 ≤ p i) → (∀ i ∉ H, p i ≤ power d (-β)) →
      0.9999994*L d ≤ B d H p → Saturated d (l/(1+l)) H p

def SaturationEventWithSlack (d n : ℕ) (G : Graph n) :=
  ∀ l p, Supersolution G l p → 0.4995 ≤ l/(1+l) → l/(1+l) ≤ 0.5001 →
    ∀ H : Finset (Fin n),
      (∀ i ∈ H, power d (-β)/2 ≤ p i) → (∀ i ∉ H, p i ≤ power d (-β)) →
      0.9999993*L d ≤ B d H p → Saturated d (l/(1+l)) H p

theorem saturated_with_slack_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (SaturationEventWithSlack d) := by
  filter_upwards [ready_eventually (by norm_num [β] : 0 < β) (by norm_num [β]),
    geom_log.eventually (eventually_ge_atTop 1000000000000),bounded_degree_sets_whp K]
    with d r hL hb
  have hc := critical_cut_whp r.hL r.hd (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine whp_pair (joint_event hb hc) (joint_whp r.hd) ?_
  rintro n hn G ⟨hb',hc'⟩ hj
  intro l p e hθ hθ' H hin hout hm
  exact saturated_with_slack r hL e hc' hb' hj hθ hθ' hin hout hm (r.hd.trans hn)

theorem saturated_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (SaturationEvent d) := by
  filter_upwards [ready_eventually (by norm_num [β] : 0 < β) (by norm_num [β]),
    geom_log.eventually (eventually_ge_atTop 1000000000000),bounded_degree_sets_whp K]
    with d r hL hb
  have hc := critical_cut_whp r.hL r.hd (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine whp_pair (joint_event hb hc) (joint_whp r.hd) ?_
  rintro n hn G ⟨hb',hc'⟩ hj
  intro l p e hθ hθ' H hin hout hm
  exact saturated r hL e hc' hb' hj hθ hθ' hin hout hm (r.hd.trans hn)

theorem activity_large : ∀ᶠ d in atTop, ∀ l : ℝ, 0 < l →
    l ≤ exp (5*log (L d)/L d) → l ≤ 1.05 ∧ l/(1+l) ≤ 0.5001 := by
  have h₁ := (geom_ll.const_mul (5:ℝ)).rexp
  rw [mul_zero,exp_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1.0001))]
    with d hd l hl hu
  rw [mul_div_assoc] at hu
  have h₂ := hu.trans_lt hd
  exact ⟨by linarith,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.saturated_whp
#print axioms Transition.Field.Fine.activity_large

