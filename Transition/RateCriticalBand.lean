import Transition.RateRealBalls
import Transition.RateCoverMean

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Classical Filter MeasureTheory
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V} {a : Forward N}
  {l B : ℝ} {hl : 0 ≤ l} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (G k) (s k)}

theorem GibbsBalls.occupancy (h : GibbsBalls a ν l hl) (v : V) :
    (∫ ω, (h.balls v).spin none ω ∂ν) = (ν {ω | ω v = true}).toReal := by
  have hm : MeasurableSet {ω : V → Bool | ω v = true} := by
    have hm' : Measurable (fun ω : V → Bool => ω v) := measurable_pi_apply _
    exact hm' (measurableSet_singleton true)
  have he : (h.balls v).spin none =
      Set.indicator {ω : V → Bool | ω v = true} (fun _ => (1:ℝ)) := by
    funext ω
    simp [GibbsBalls.balls,site,Set.indicator]
  rw [he,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem cover_band (hd : 0 < d) (hL : 100 ≤ L d)
    (r : RateHighReady d B) (hl₁ : 1 ≤ l) (hlB : l ≤ B)
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ha : CoverLimit N v c ν id) (h : GibbsBalls a ν l hl) :
    L d-22*log (L d) ≤ d*(ν {ω | ω v = true}).toReal ∧
      d*(ν {ω | ω v = true}).toReal ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  let b := h.balls v
  obtain ⟨x,φ,hx,_,hsub⟩ := b.shell.subsequence
  have hh := b.shell.occupancy (φ:=fun k => 2*φ k) (x:=x) (hsub.mono fun _ h₀ => h₀.1)
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (x ω)) :=
    hsub.mono fun ω hw => hw.1.congr (fun k => h.field v (φ k) ω)
  have he := limit_equation (by linarith : 0 < l) hx (u:=fun k => b.field (2*φ k+1))
    (fun k => Eventually.of_forall (b.aligned hd (by linarith) _)) (hsub.mono fun _ h₀ => h₀.2)
  letI : IsProbabilityMeasure (ν.map x) := isProbabilityMeasure_map hx.aemeasurable
  obtain ⟨τ,ht,ht',ht₀⟩ := choose_threshold (ν.map x) (by linarith : 0 < L d)
  obtain ⟨ψ,hψ,happ⟩ := ha.approx a.rev hl (fun k => 2*φ k+2) x hx hlim ht₀
  have ht₁ := happ.band hd hL r hl₁ hlB ht ht' (hψ.eventually hg)
    (fun k i => graph_unit hl _ _ i i) he
  rw [integral_map hx.aemeasurable measurable_fst.aestronglyMeasurable] at ht₁
  rw [← h.occupancy v,← hh]
  exact ht₁

/-- R2, Lemma critical-band. The graph event is independent of the sequence,
the occupations, the covering laws, their limit, and the activity. -/
theorem critical_band_of_balls (B : ℝ) :
    ∃ D : ℕ, ∀ d ≥ D,
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m ≥ n₀, Even (m*d) → d < m →
      let Ω := {H : SimpleGraph (Fin m) // ∀ v, (H.neighborSet v).ncard = d}
      0 < Fintype.card Ω ∧
        1-ε ≤ ((univ.filter (fun H : Ω => Event d m H.val)).card:ℝ)/Fintype.card Ω) ∧
    ∀ (V : Type) (N : V → Fin d → V) (v : V) (a : Forward N)
      (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
      (∀ᶠ k in atTop, Event d (n k) (G k)) →
      ∀ (s : ∀ k, Fin (n k) → Bool) (c : ∀ k, RandomCover N v (G k) (s k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν → CoverLimit N v c ν id →
      ∀ l : ℝ, ∀ hl : 1 ≤ l, l ≤ B → GibbsBalls a ν l (zero_le_one.trans hl) →
      log d-22*log (log d) ≤ d*(ν {ω | ω v = true}).toReal ∧
      d*(ν {ω | ω v = true}).toReal ≤ 2*(l/(1+l))*log d+28*log (log d) := by
  apply eventually_atTop.mp
  filter_upwards [large_degree,rate_high_ready B,event_whp] with d hd r he
  constructor
  · intro ε hε
    obtain ⟨m₀,h₀⟩ := he (min ε (1/2)) (by positivity)
    refine ⟨m₀,fun m hm hem hd' => ?_⟩
    have hp := h₀ m hm hem hd'
    unfold uniformProb at hp
    constructor
    · change 0 < Fintype.card (RegularGraph d m)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
      linarith [min_le_right ε (1/2)]
    · exact (sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp
  · intro V N v a n G hg s c ν _ ha l hl hlB h
    exact cover_band hd.1 (by linarith [hd.2]) r hl hlB hg ha h

end
end Transition.Band
#print axioms Transition.Band.critical_band_of_balls
