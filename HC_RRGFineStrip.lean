import HC_RRGEventTransport
import HC_RRGFiniteTransport
import Transition.FineSemantic

namespace HC_RRG
open Classical Filter Real P8Hardcore Transition
noncomputable section
set_option maxHeartbeats 700000

/-- Revised B.6 on one graph, for the single-site heat bath on the original graph. -/
def FineStripAt {n : ℕ} (G : Graph n) (d : ℕ) (bstar K c : ℝ) : Prop :=
  ∀ v : ℝ, K * ((d:ℝ)^(-(1/3):ℝ) * (Real.log d)^(-(2/3):ℝ)) ≤ v →
    v ≤ 0.01 / Real.log d → ∀ b : ℝ, bstar + v ≤ b → b ≤ Real.log 1.05 →
      let P := heatBath G (Real.exp b)
      let w := literalMass G (Real.exp b)
      let r := c * ((n:ℝ) / d) * (Real.sqrt (Real.log d) * v^(1.5:ℝ))
      (∀ t : ℕ, (∀ X : State G, Relaxed.Native51.tv P w t X ≤ 1/4) →
        Real.exp r ≤ (t:ℝ)) ∧ Relaxed.Native51.poincare P w ≤ Real.exp (-r)

/-- The bounded-activity part of the slow-mixing and spectral-gap bounds,
with absolute constants and one high-probability event for all activities. -/
def FineStrip : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    Native11.graphEvent d (fun _n G =>
      ∀ s bstar : ℝ, Native192.base d s → Native192.turn d s bstar →
        FineStripAt G d bstar K c)

private theorem fine_strip_heat_bath {d n : ℕ} (G : Graph n) (hn : 0 < n)
    {v z : ℝ} (hz : 0 < z)
    (hjump : (1:ℝ) ≤ (1/20)*Real.sqrt (v/Real.log d)*((n:ℝ)/d))
    (hlower : Relaxed.Native51.lower G d v z) :
    (∀ t : ℕ, (∀ X : State G,
      Relaxed.Native51.tv (heatBath G z) (literalMass G z) t X ≤ 1/4) →
        Real.exp (Relaxed.Native51.exponent n d v) ≤ (t:ℝ)) ∧
      Relaxed.Native51.poincare (heatBath G z) (literalMass G z) ≤
        Real.exp (-(Relaxed.Native51.exponent n d v)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold Relaxed.Native51.lower at hlower
  rw [Relaxed.Native51.measure_eq, ← literal_law] at hlower
  have hk := fin_heat_kernel G hz
  have hs := fin_heat_stationary G hz
  have hr := literal_heat_reversible G hz
  obtain ⟨hmix,hgap⟩ := hlower (heatBath G z) hk.1 hk.2
    (congrFun hs) (heat_jump_bound G hz hjump)
  exact ⟨hmix,hgap hr⟩

theorem fineStrip : FineStrip := by
  obtain ⟨K,hK,D,hD⟩ := Relaxed.corollary53_semantic_proved
  refine ⟨K,1/320,hK,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_gt_atTop (1:ℕ)] with d hd hd1
  have hG : Native11.graphEvent d (Relaxed.native53Event K d) := (hD d hd).2
  apply graph_event_eventual_mono hG
  filter_upwards [uniform_jump_budget hd1 hK (show (0:ℝ) < 1/20 by norm_num)] with n hn
  intro G hdn hg s bstar hs hb v hv hu b hmin hmax
  have hmin' : bstar+v ≤ Real.log (Real.exp b) := by simpa only [Real.log_exp] using hmin
  have hmax' : Real.exp b ≤ 1.05 := (Real.le_log_iff_exp_le (by norm_num)).mp hmax
  have hlower := (hg s hs v hv hu).1 bstar (Real.exp b) hb (Real.exp_pos b) hmin' hmax'
  exact fine_strip_heat_bath G (Nat.zero_lt_of_lt hdn) (Real.exp_pos b) (hn v hv) hlower

end
end HC_RRG

#print axioms HC_RRG.fineStrip
