import Transition.GeometryVacancyFieldSmall
import Transition.GeometryVacancyFieldPenaltyBound
import Transition.GeometryVacancyFieldMiddleExterior
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

/-- R2 (cr:profile) alternative for exact finite branch fields, with
the same constants as in the manuscript. -/
def Dichotomy (C : ℝ) (d n : ℕ) (G : Graph n) :=
  let β := jointSmall C/10000
  let c := jointKappa C/10
  ∀ s : ℝ, Scale d s → ∀ l : ℝ, ∀ p : Fin n → ℝ, Equations G l p →
  ∀ H : Finset (Fin n),
  (∀ i ∈ H, power d (-β)/2 ≤ p i) →
  (∀ i ∉ H, p i ≤ power d (-β)) →
  (H.card:ℝ) ≤ 2*(y d β*N n d) ∨
    ∃ x ∈ Set.Ioc (0:ℝ) 0.15, -0.1 ≤ log l-x ∧
      slope d s x (log l) ≤ power d (-2*c) ∧
      |Vacancy.mass d p-(L d+log l-log x)| ≤ power d (-2*c)

theorem dichotomy_whp (hC : 1000 ≤ C) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun n G =>
      Dichotomy C d n G ∧ JointProperty d (jointKappa C) n G ∧
      Claim d (jointSmall C/10000) n G ∧ CriticalCuts 1000 d G ∧
      UniqueExpansion (jointSmall C/10000/100) d n G) := by
  let β := jointSmall C/10000
  have hC' : 1 ≤ C := by linarith
  obtain ⟨hβ,hβ',hk,hk'⟩ := exponents hC'
  filter_upwards [middle_profile_whp hC,lemma63_proved C hC',wide_eventually hβ hβ',
    middle_slack hk hk',joint_beta_degree hC'] with d h₀ h₁ w hsl hd
  refine whp_pair h₀ h₁ ?_
  rintro n hn G ⟨hmid,hbig,hv,hc,hcuts,hexp⟩ hprop
  refine ⟨?_,hprop,hv,hcuts,hexp⟩
  intro s hs l p e H hin hout
  have r := w.toReady
  have hN : 1 ≤ N n d := (one_le_div r.hp).mpr (Nat.cast_le.mpr hn.le)
  have hn' := r.hd.trans hn
  have hh := hcuts _ (Or.inl rfl)
  rcases le_total (B d H p) (0.986*L d) with hb|hb
  · exact Or.inl (small w hn' e hc hh hv hin hout hb)
  right
  have hL : 0 < L d := by linarith [r.hL]
  have hb' : 0.985*L d ≤ B d H p := by linarith
  obtain ⟨hH,hlarge⟩ := hbig s hs l p e H hin hout
  rcases le_total ((1+β/5)*L d) (B d H p) with hu|hu
  · exact hlarge hu
  have hg := good w hn' e hc hh hv hout (hH hb').1 hb' hu
  obtain ⟨hθ,hB⟩ := penalized hC' r hN e hs hprop hd hin (hH hb').1 hb hg
  obtain ⟨x,hx,_⟩ := exterior_exists r.hd (log l) (B d H p)
  have hX := (hmid s hs l p e H hin hout hb' hu).2 x hx
  have hl : exp (log l) ≤ 1.05 := by rw [exp_log e.activity]; exact e.bounded
  rw [mass_split d H p]
  exact ⟨x,middle_exterior r hs hsl.1 hsl.2.1 hsl.2.2 hl hθ hB hx hX⟩

end
end Transition.Field
#print axioms Transition.Field.dichotomy_whp
