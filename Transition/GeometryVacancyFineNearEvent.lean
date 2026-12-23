import Transition.GeometryVacancyFineNearFinite
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


def Event (d n : ℕ) (G : Graph n) :=
  Fine.Event d n G ∧ Rate.Event d n G ∧ Hit.Claim d n G ∧ Cut.Estimate d n G ∧ 0 < n

theorem event_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (Event d) := by
  filter_upwards [degree_large,Fine.event_whp,lemma72_proved] with d q h h₁
  refine joint_event h (joint_event (Rate.event_whp q.pos) (joint_event h₁ ?_))
  exact whp_pair (Cut.estimate_whp q.pos q.hl) h₁
    (fun _ hn _ h' _ => ⟨h',q.pos.trans hn⟩)

def Profile (d : ℕ) (s b r : ℝ) :=
  ∃ x : ℝ, 0 < x ∧ x ≤ 0.0002 ∧ slope d s x b ≤ 13*power d (-0.241) ∧
    |r-(L d+b-log x)| ≤ 2*power d (-0.242)

theorem approximate (q : Degree d) (hs : Scale d s) (hg : Event d n G)
    (e : Supersolution G l p) (hlo : 0.999 ≤ l)
    (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (hu : l ≤ exp (5*log (L d)/L d)) (hh : Concentrated d l p)
    (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1)
    {r : ℝ} (hr : |Vacancy.mass d p-r| ≤ power d (-0.242)) :
    Profile d s (log l) r := by
  have hd (t : ℝ) : Holds d t (power d (-t)) :=
    ⟨half_le_self (rpow_nonneg q.hp.le _),le_rfl⟩
  have h : Levels d (power d (-0.105)) (power d (-0.180)) (power d (-0.225)) (power d (-0.245)) :=
    ⟨hd _,hd _,hd _,hd _⟩
  have h₀ := close q hs e hθ hu hθ' hh hg.2.1
  have h₁ := second q h hs e hθ hθ' h₀ hg.2.1
  have h₂ := high_bounds q h hs e hu hh h₀ h₁
  let A := level (power d (-0.245)) p
  have ha : top p ⊆ A := level_subset (le_trans
    (width q (by norm_num : (0.0001:ℝ) ≤ 0.245)) (by norm_num))
  have hb : ∀ i ∉ A, p i ≤ power d (-0.245) :=
    fun i hi => le_of_not_gt fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have W : Scene d G l s A p := ⟨q,hg.2.2.2.2,hs,e,hm,hθ,hθ',hlo,h₀,h₂,
    h₁.2.2.1,ha,hb,hg.2.2.1,hg.2.2.2.1⟩
  obtain ⟨h₃,h₄⟩ := W.finite_profile h₁.2.2.2.1
  refine ⟨_,W.small_mass.1,W.small_mass.2,h₃,?_⟩
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₄
  obtain ⟨h₇,h₈⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith only [h₅,h₈],by linarith only [h₆,h₇]⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.event_whp
#print axioms Transition.Field.Fine.Refined.approximate
