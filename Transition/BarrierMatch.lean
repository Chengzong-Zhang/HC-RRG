import Transition.BarrierUniform
import Transition.Strip
namespace Transition
noncomputable section
open Real Filter Set P8Hardcore
open scoped Topology

/-- Graph-side input only. Two lower estimates (m and m₁) and the integrated
spectral upper estimate with the actual d-dependent shift. -/
def BarrierSandwich : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < 0.01 ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ WithHighProbabilityDegree d fun m G =>
      ∀ s b₁, Scale d s → Turn d s b₁ →
      ∀ b : ℝ, 0 ≤ b → b ≤ Real.log 1.05 → Rates G d b fun y =>
        barrier d s b - C * power d (-0.302) - τ m ≤ y ∧
        (0 < b-b₁ → b-b₁ ≤ power d (-0.1) → barrier d s b - C * zeta d - τ m ≤ y) ∧
        y ≤ barrier d s (b + shift d c b) +
          3 * shift d c b * max (b-b₁+shift d c b) 0 + τ m

theorem rates_mono {m d : ℕ} {G : Graph m} {b : ℝ} {A B : ℝ → Prop}
    (hr : Rates G d b A) (h : ∀ y, A y → B y) : Rates G d b B := by
  obtain ⟨hg,t,ht,hp,hu,hv⟩ := hr
  exact ⟨hg,t,ht,hp,h _ hu,h _ hv⟩

theorem rate_of_sandwich (hsw : BarrierSandwich) : Theorem192 := by
  obtain ⟨c,C,hc,hc',hC,hsw⟩ := hsw
  obtain ⟨η,hη,he⟩ := relative_barrier_proved c hc
  have hη' : Tendsto (fun d => (C+1)*η d) atTop (𝓝 0) := by
    simpa using hη.const_mul (C+1)
  refine ⟨thresholds_proved,c,C,hc,hc',hC,_,hη',?_⟩
  filter_upwards [hsw,he,large_degree] with d hw hd hL
  obtain ⟨τ,hτ,hr⟩ := hw
  refine ⟨τ,hτ,whp_pair hr hr ?_⟩
  intro m _ G h _ s b₁ hs hb
  have hp : 0 < (d:ℝ) := by exact_mod_cast hL.1
  constructor
  · intro b hlo hhi
    have hv : 0 < b-b₁ := lt_of_lt_of_le (by unfold power; positivity : 0 < power d (-0.24))
      (by linarith)
    obtain ⟨hH,herr,_,hcost⟩ := hd.2 s b₁ hs hb b hlo hhi
    apply rates_mono (h s b₁ hs hb b (by linarith [hb.1]) hhi)
    intro y hy
    have hl : barrier d s b - C * layerError d (b-b₁) - τ m ≤ y := by
      unfold layerError
      split
      · next hn => exact hy.2.1 hv hn
      · exact hy.1
    have hn := mul_nonneg hd.1 hH.le
    apply abs_le.mpr
    constructor
    · linarith only [hl,mul_le_mul_of_nonneg_left herr hC.le,hn]
    · linarith only [hy.2.2,hcost,mul_nonneg hC.le hn]
  · intro b hlo hhi
    exact rates_mono (h s b₁ hs hb b hlo hhi) (fun y hy => ⟨hy.1,hy.2.2⟩)

theorem slow_of_strip_and_sandwich (strip : StripInput) (hr : BarrierSandwich) :
    Theorem13 := slow_of_strip strip (rate_of_sandwich hr) three_halves_proved

end
end Transition
#print axioms Transition.rate_of_sandwich
