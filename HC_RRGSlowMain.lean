import HC_RRGSlowDeterministic2
import HC_RRGEventTransport

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 350000

def OldSlowEvent (d : ℕ) (K c c' η : ℝ) (τ : ℕ → ℝ) (n : ℕ) (G : Graph n) : Prop :=
  ∀ s bstar, Native192.base d s → Native192.turn d s bstar →
    Native13.arbitraryKernel G d bstar K c c' ∧ Native192.sharp G d s bstar η (τ n)

def NewSlowEvent (d : ℕ) (K c η : ℝ) (τ : ℕ → ℝ) (n : ℕ) (G : Graph n) : Prop :=
  ∀ s bstar, Native192.base d s → Native192.turn d s bstar →
    HeatBathSlowAt G d bstar K c ∧ Native192.sharp G d s bstar η (τ n)

theorem slow_graph {d : ℕ} (hd : 1 < d) {K c c' η : ℝ} {τ : ℕ → ℝ}
    (hK : 0 < K) (hc' : 0 < c')
    (hG : Native11.graphEvent d (OldSlowEvent d K c c' η τ)) :
    Native11.graphEvent d (NewSlowEvent d K c η τ) := by
  apply graph_event_eventual_mono hG
  filter_upwards [uniform_jump_budget hd hK hc'] with n hsize
  intro G hdn hg
  unfold OldSlowEvent at hg
  unfold NewSlowEvent
  intro s bstar hs hb
  have hh := hg s bstar hs hb
  exact ⟨slow_specialize (Nat.zero_lt_of_lt hdn) G hh.1 hsize,hh.2⟩

def SlowMixing : Prop :=
  Native192.thresholds ∧ Native13.powerLaw ∧ ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
      ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧
        Native11.graphEvent d (fun n G =>
          ∀ s bstar : ℝ, Native192.base d s → Native192.turn d s bstar →
            HeatBathSlowAt G d bstar K c ∧
            ∀ b : ℝ, bstar+(d:ℝ)^(-0.24:ℝ) ≤ b → b ≤ Real.log 1.05 →
              NativeRates.pair G (Real.exp b) d
                (fun y => |y-Native192.drop d s b| ≤ η d*Native192.drop d s b+τ n))

theorem slowMixing : SlowMixing := by
  unfold SlowMixing
  have h := theorem13_semantic_proved
  unfold Theorem13Semantic at h
  obtain ⟨ht,hp,K,c,c',hK,hc,hc',η,hη,h⟩ := h
  refine ⟨ht,hp,K,c,hK,hc,η,hη,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℕ)] with d hd hdp
  obtain ⟨τ,hτ,hG⟩ := hd
  have hOld : Native11.graphEvent d (OldSlowEvent d K c c' (η d) τ) := hG
  have hNew := slow_graph hdp hK hc' hOld
  exact ⟨τ,hτ,hNew⟩

end
end HC_RRG
#print axioms HC_RRG.slowMixing
#print axioms HC_RRG.graph_event_eventual_mono
#print axioms HC_RRG.slow_graph
