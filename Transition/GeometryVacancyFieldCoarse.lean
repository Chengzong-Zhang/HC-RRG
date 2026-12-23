import Transition.GeometryVacancyFieldHomogeneous
import Transition.GeometryVacancyFieldEvent
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}
variable {w : V} {b : Forward N} {hl : 0 ≤ l} {φ : ℕ → ℕ}

def CoarseEmpirical (d : ℕ) (z : ℝ) :=
  ∀ (V : Type) (N : V → Fin d → V) (v : V) (b : Forward N), TreeShape b →
  ∀ (m : ℕ → ℕ) (F : ∀ k, SimpleGraph (Fin (m k))),
    (∀ᶠ k in atTop, FieldEvent d (m k) (F k)) →
    ∀ (s : ∀ k, Fin (m k) → Bool) (c : ∀ k, RandomCover N v (F k) (s k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
      (∀ S : Finset V, Tendsto (fun k => (c k).freq S) atTop
        (𝓝 (fun y => (ν {ω | readSpin S ω = y}).toReal))) →
    ∀ t, Scale d t → ∀ l : ℝ, 1/(2*(d:ℝ)) ≤ l → Gibbs N ν l →
      (l ≤ 1.05 → ¬Homogeneous b v ν l →
        HasProfile d t (log l) (d*(ν {ω | ω v = true}).toReal) (power d (-2*z))) ∧
      (∀ b₁, Turn d t b₁ → l ≤ exp (b₁-power d (-z)) → Homogeneous b v ν l)

theorem coarse_of_wide (w : Wide d β) (hL : 100000000 ≤ L d) :
    CoarseEmpirical d (jointKappa 1000/10) := by
  intro V N v b ht m F hg s c ν hν hc t hs l hlow h
  have ha : CoverLimit N v c ν id := ⟨read_measurable,hc⟩
  have hd := w.hd
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hlow
  obtain ⟨q,hq⟩ := reference_exists hd hl
  constructor
  · intro hu hne
    exact (empirical_profile hd (anchor w hl hu hq) hs hg ht ha h).resolve_left hne
  · intro b₁ hb hl'
    exact empirical_rigidity hd hL (anchor w hl (field_interval hb hl') hq)
      hs hb hl' hg ht ha h

/-- R2 §6.1 and §6.2. The event and absolute exponent are common to
all activities and all empirical sequences. -/
theorem coarse_rigidity_proved :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ d : ℕ in atTop,
      ((∃! t, Scale d t) ∧ ∀ t, Scale d t → ∃! b₁, Turn d t b₁) ∧
      WithHighProbabilityDegree d (FieldEvent d) ∧ CoarseEmpirical d z := by
  obtain ⟨hβ,hβ',hκ,_⟩ := exponents (by norm_num : (1:ℝ) ≤ 1000)
  refine ⟨jointKappa 1000/10,by positivity,?_⟩
  filter_upwards [thresholds_proved,large_degree,wide_eventually hβ hβ',field_event_whp]
    with d ht hd hw hg
  exact ⟨ht,hg,coarse_of_wide hw hd.2⟩

end
end Transition.Field
#print axioms Transition.Field.coarse_rigidity_proved
