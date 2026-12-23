import Transition.RateCriticalBand
import Transition.RateCompletion

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Classical Filter MeasureTheory
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N}
  {l : ℝ} {ν : Measure (V → Bool)}

/-- Reindex the conditional law through the full configuration bijection.
No conditional information other than exterior spins is used. -/
theorem Gibbs.balls (h : Gibbs N ν l) (ht : TreeShape a) (hl : 0 ≤ l) :
    GibbsBalls a ν l hl := by
  intro v k
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := (ht.encode v k).surjective y
    simp_rw [ht.law hl]
    exact (h _).1 x
  · intro F g hg hg'
    have he (s : V → Bool) :
        (∑ y, ballLaw l hl (a.ball hl v k s) y*F y) =
          ∑ x, spec N l (radius N (k+2) v) s x*F (ht.encode v k x) := by
      rw [← Equiv.sum_comp (ht.encode v k)]
      simp_rw [ht.law hl]
    simp_rw [he]
    simpa only [Function.comp_apply,ht.encode_read] using
      (h (radius N (k+2) v)).2 (F ∘ ht.encode v k) g hg hg'

theorem read_measurable (S : Finset V) (x : ↑S → Bool) :
    MeasurableSet {s : V → Bool | readSpin S s = x} := by
  have hm : Measurable (readSpin S) := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  exact hm (measurableSet_singleton x)

/-- R2, Lemma critical-band. The graph event is independent of the sequence,
the occupations, the covering laws, their limit, and the activity. -/
theorem critical_band_proved (B : ℝ) :
    ∃ D : ℕ, ∀ d ≥ D,
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m ≥ n₀, Even (m*d) → d < m →
      let Ω := {H : SimpleGraph (Fin m) // ∀ v, (H.neighborSet v).ncard = d}
      0 < Fintype.card Ω ∧
        1-ε ≤ ((univ.filter (fun H : Ω => Event d m H.val)).card:ℝ)/Fintype.card Ω) ∧
    ∀ (V : Type) (N : V → Fin d → V) (v : V) (a : Forward N), TreeShape a →
      ∀ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
      (∀ᶠ k in atTop, Event d (n k) (G k)) →
      ∀ (s : ∀ k, Fin (n k) → Bool) (c : ∀ k, RandomCover N v (G k) (s k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν → (∀ S : Finset V,
        Tendsto (fun k => (c k).freq S) atTop
          (𝓝 (fun x => (ν {s | readSpin S s = x}).toReal))) →
      ∀ l : ℝ, 1 ≤ l → l ≤ B → Gibbs N ν l →
      log d-22*log (log d) ≤ d*(ν {ω | ω v = true}).toReal ∧
      d*(ν {ω | ω v = true}).toReal ≤ 2*(l/(1+l))*log d+28*log (log d) := by
  obtain ⟨D,hD⟩ := critical_band_of_balls B
  refine ⟨D,fun d hd => ⟨(hD d hd).1,?_⟩⟩
  intro V N v a ht n G hg s c ν hν hlim l hl hlB h
  exact (hD d hd).2 V N v a n G hg s c ν hν ⟨read_measurable,hlim⟩ l hl hlB
    (h.balls ht (zero_le_one.trans hl))

end
end Transition.Band
#print axioms Transition.Band.Gibbs.balls
#print axioms Transition.Band.critical_band_proved
