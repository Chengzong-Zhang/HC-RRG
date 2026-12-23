import Transition.GeometryVacancySecond
import Transition.GeometryVacancyEarly

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

/-- R2, Lemma 6.4. All weights on the continuum, all hitting sets, and
all three regimes on one graph. The two O-constants are 7 and 23. -/
def Claim (d : ℕ) (β : ℝ) (n : ℕ) (G : Graph n) :=
  ∀ H : Finset (Fin n), ∀ w : Fin n → ℝ,
    (∀ i, 0 ≤ w i ∧ w i ≤ 0.514) → (∀ i ∉ H, w i = 0) →
    let B := mass d w
    let v := y d β
    let m := trunc d β
    let test := fun (Y : Finset (Fin n)) (a : ℝ) =>
      Y ⊆ H ∧ Y.card = ⌊v*N n d⌋₊ ∧
      ∀ i ∈ Y, a*d ≤ (d:ℝ)-degreeInto G H i
    ((H.card:ℝ) ≤ 5*N n d*L d*power d β → B ≤ 0.986*L d →
      power d (-0.99) ≤ total G H w 1/n ∧
      ∀ Y, test Y 0.9 → 0.25*v*total G H w 1 ≤ tested G H Y w 1) ∧
    ((H.card:ℝ) ≤ 10*N n d*L d → 0.984*L d ≤ B → B ≤ (1+β/4)*L d →
      |((d:ℝ)/n*total G H w m)/(d*exp (-B))-1| ≤ 7*power d (-β/3) ∧
      0 < total G H w m ∧ (graphExcess G H w m:ℝ) ≤ L d^2*N n d ∧
      ∀ Y, test Y (1-v) → v*(1-wMean Y w-23*v) ≤ tested G H Y w m/total G H w m) ∧
    ((H.card:ℝ) ≤ 10*N n d*L d → (1+β/6)*L d ≤ B →
      (d:ℝ)/n*total G H w m ≤ 2*power d (-β/6) ∧
      (graphExcess G H w m:ℝ) ≤ L d^2*N n d)

theorem claim (r : Ready d β) (hys : y d β ≤ 0.01) (hn : 0 < n)
    (hn' : 1 ≤ y d β^2*N n d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (he : allEvents d β n G) (hc : CriticalCut 1000 (1/2) d G) :
    Claim d β n G := by
  intro H w hw hsw B v m test
  refine ⟨?_,?_,?_⟩
  · intro hs hB
    refine ⟨first_total r hys hn hG he hs hw hsw hB,?_⟩
    rintro Y ⟨hy,hY,hout⟩
    exact first_hits r hys hn hG he hs hw hsw hB hn' hY hy hout
  · intro hs hB hu
    have h : Admissible d β G H w := ⟨hn,hG,he,hc,hs,hw,hsw,hB⟩
    obtain ⟨h₀,h₁,h₂⟩ := second_total r h hu
    refine ⟨h₀,h₁,h₂,?_⟩
    rintro Y ⟨hy,hY,hout⟩
    exact (le_div_iff₀ h₁).mpr (second_hits r h hu hys hn' hY hy hout)
  · intro hs hB
    have hh : 0.984*L d ≤ B := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [r.pos] : 0.984 ≤ 1+β/6) (by linarith [r.hL])) hB
    exact third_case r ⟨hn,hG,he,hc,hs,hw,hsw,hh⟩ hB

theorem claim_whp (hβ : 0 < β) (hu : β ≤ 0.001) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (Claim d β) := by
  filter_upwards [ready_eventually hβ hu,y_small hβ,all_events_whp hβ hu,critical_cuts_whp]
    with d r hs ha hb
  intro ε hε
  obtain ⟨m,hm⟩ := joint_event ha hb ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp (floor_ok r)
  refine ⟨max m k,fun n hn he hd => ?_⟩
  refine (hm n ((le_max_left _ _).trans hn) he hd).trans ?_
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card (fun G hG => ?_)
  simp only [mem_filter] at hG ⊢
  obtain ⟨_,h₁,h₂⟩ := hG
  exact ⟨mem_univ _,claim r hs (r.hd.trans hd) (hk n ((le_max_right _ _).trans hn))
    G.property h₁ (h₂ _ (Or.inl rfl))⟩

end
end Transition.Vacancy
#print axioms Transition.Vacancy.claim_whp

