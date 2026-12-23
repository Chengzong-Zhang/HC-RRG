import Transition.GeometryVacancyFieldAverage
import Transition.GeometryVacancyFieldSlack

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def LargeProfile (C : ℝ) (d n : ℕ) (G : Graph n) :=
  let β := jointSmall C/10000
  ∀ s : ℝ, Scale d s → ∀ l : ℝ, ∀ p : Fin n → ℝ, Equations G l p →
  ∀ H : Finset (Fin n),
  (∀ i ∈ H, power d (-β)/2 ≤ p i) →
  (∀ i ∉ H, p i ≤ power d (-β)) →
  let b := log l
  (0.985*L d ≤ B d H p →
    (H.card:ℝ) ≤ 10*N n d*L d ∧ 0.48 ≤ h b ∧
    B d H p ≤ h b*s+power d (-jointKappa C/3)) ∧
  ((1+β/5)*L d ≤ B d H p →
    ∃ x ∈ Set.Ioc (0:ℝ) 0.15, -0.1 ≤ b-x ∧
      slope d s x b ≤ power d (-2*(jointKappa C/10)) ∧
      |Vacancy.mass d p-(L d+b-log x)| ≤ power d (-2*(jointKappa C/10)))

/-- Only the large-B branch of cr:profile. The field satisfies exact local
branch equations here. No assertion about exactness for finite-graph marginals
is required or made. -/
theorem large_profile_whp (hC : 1000 ≤ C) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (LargeProfile C d) := by
  let β := jointSmall C/10000
  have hC' : 1 ≤ C := by linarith
  obtain ⟨hβ,hβ',hk,hk'⟩ := exponents hC'
  filter_upwards [joint_graph_profile hC,lemma64_proved C hC',ready_eventually hβ hβ',
    exterior_slack hk hk'] with d hj hv r hsl
  refine whp_pair hj hv ?_
  intro n hdn G h₁ h₂
  unfold LargeProfile
  dsimp only
  intro s hs l p e H hin hout
  have hl : exp (log l) ≤ 1.05 := by rw [exp_log e.activity]; exact e.bounded
  have hn := r.hd.trans hdn
  let S := H.filter (fun i => jointSmall C < p i)
  let T := H \ S
  have hS : S ⊆ H := filter_subset _ _
  have hST : Disjoint S T := disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  have hU : S ∪ T = H := union_sdiff_of_subset hS
  have hs₀ (i : Fin n) (hi : i ∈ S) : jointSmall C ≤ h (log l-z l (p i)) := by
    rw [e.logistic]
    exact (mem_filter.mp hi).2.le
  have ht₀ (i : Fin n) (hi : i ∈ T) :
      power d (-β)/2 ≤ h (log l-z l (p i)) ∧ h (log l-z l (p i)) ≤ 2*jointSmall C := by
    rw [e.logistic]
    obtain ⟨hh,hnot⟩ := mem_sdiff.mp hi
    have hu : p i ≤ jointSmall C := le_of_not_gt (fun ht => hnot (mem_filter.mpr ⟨hh,ht⟩))
    exact ⟨hin i hh,by linarith [(e.sites i).1]⟩
  have hfield := (h₁ s (log l) hs hl S T hST (fun i => z l (p i)) hs₀ ht₀ e.joint_test).2
  simp only [e.logistic,high_mass S T hST hU] at hfield
  have hN : 0 < N n d := div_pos (Nat.cast_pos.mpr hn) r.hp
  have hstep (hb : 0.985*L d ≤ B d H p) : (H.card:ℝ) ≤ 10*N n d*L d ∧
      0.48 ≤ h (log l) ∧ B d H p ≤ h (log l)*s+power d (-jointKappa C/3) := by
    obtain ⟨_,ha,hb',hc⟩ := hfield hb
    rw [← add_div,← Nat.cast_add,← card_union_of_disjoint hST,hU,div_lt_iff₀ hN] at hb'
    exact ⟨by linarith only [hb'],ha,hc⟩
  refine ⟨hstep,?_⟩
  intro hb
  have hh := hstep ((mul_le_mul_of_nonneg_right
    (by linarith : 0.985 ≤ 1+jointSmall C/10000/5) (by linarith [r.hL])).trans hb)
  obtain ⟨hm,hm'⟩ := low_mass r e hn hout h₂ hh.1 hb
  rw [mass_split d H p]
  exact large_exterior r hs hsl.1 hsl.2.1 hsl.2.2 hl hh.2.1 hb hh.2.2 hm hm'

theorem joint_profile_events (hC : 1000 ≤ C) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun n G =>
      LargeProfile C d n G ∧ Claim d (jointSmall C/10000) n G ∧
      CriticalCuts 1000 d G ∧ UniqueExpansion (jointSmall C/10000/100) d n G) := by
  have hC' : 1 ≤ C := by linarith
  have hb := (exponents hC').1
  filter_upwards [large_profile_whp hC,lemma64_proved C hC',critical_cuts_whp,
    unique_expansion_whp (by positivity : 0 < jointSmall C/10000/100)] with d ha hv hc he
  exact joint_event ha (joint_event hv (joint_event hc he))
end
end Transition.Field
#print axioms Transition.Field.large_profile_whp
#print axioms Transition.Field.joint_profile_events


