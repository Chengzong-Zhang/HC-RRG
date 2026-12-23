import Transition.GeometryVacancyFieldRobust
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
open Supersolution

def Entry (d n : ℕ) (G : Graph n) :=
  let α := jointSmall 1000/10000
  ∀ s, Scale d s → ∀ l p, Supersolution G l p →
  (d:ℝ)/n*totalMismatch G l p ≤ 1 →
  ∀ H : Finset (Fin n),
  (∀ i ∈ H, power d (-α)/2 ≤ p i) →
  (∀ i ∉ H, p i ≤ power d (-α)) →
  (H.card:ℝ) ≤ 2*(y d α*N n d) ∨ L d-0.1 ≤ B d H p

theorem entry_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (Entry d) := by
  let α := jointSmall 1000/10000
  have hC : 1 ≤ (1000:ℝ) := by norm_num
  obtain ⟨hα,hα',hk,hk'⟩ := exponents hC
  filter_upwards [Supersolution.middle_profile_whp (le_refl (1000:ℝ)),lemma63_proved 1000 hC,
    wide_eventually hα hα',middle_slack hk hk',joint_beta_degree hC] with d h₀ h₁ w hsl hd
  refine whp_pair h₀ h₁ ?_
  rintro n hn G ⟨hmid,hbig,hv,hc,hcuts,_⟩ hprop
  intro s hs l p e hm H hin hout
  have r := w.toReady
  have hN : 1 ≤ N n d := (one_le_div r.hp).mpr (Nat.cast_le.mpr hn.le)
  have hn' := r.hd.trans hn
  have hh := hcuts _ (Or.inl rfl)
  rcases le_total (B d H p) (0.986*L d) with hb|hb
  · exact Or.inl (Supersolution.small w hm hn' e hc hh hv hin hout hb)
  right
  have hL : 0 < L d := by linarith [r.hL]
  have hb' : 0.985*L d ≤ B d H p := by linarith
  obtain ⟨hH,_⟩ := hbig s hs l p e H hin hout
  rcases le_total ((1+α/5)*L d) (B d H p) with hu|hu
  · linarith only [hu,mul_pos (show 0 < α from hα) hL]
  have hg := Supersolution.good w hm hn' e hc hh hv hout (hH hb').1 hb' hu
  obtain ⟨hθ,hB⟩ := Supersolution.penalized hC r hN e hs hprop hd hin (hH hb').1 hb hg
  obtain ⟨x,hx,_⟩ := exterior_exists r.hd (log l) (B d H p)
  have hX := (hmid s hs l p e hm H hin hout hb' hu).2 x hx
  have hl : exp (log l) ≤ 1.05 := by rw [exp_log e.activity]; exact e.bounded
  obtain ⟨hx',hbx,_⟩ := middle_exterior r hs hsl.1 hsl.2.1 hsl.2.2 hl hθ hB hx hX
  linarith only [exterior_log r.hd hx,hbx,log_le_sub_one_of_pos hx.1,hx'.2]

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.entry_whp

