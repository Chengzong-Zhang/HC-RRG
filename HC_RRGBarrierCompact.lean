import Transition.PaperProof

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

-- H.3: barrier bounds and uniform sharp regime, same finite-size error
-- sequence for the two observables and all activities.
def BarrierBounds : Prop :=
  Native192.thresholds ∧ ∃ c C : ℝ, 0 < c ∧ c < 0.01 ∧ 0 < C ∧
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
      ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ Native11.graphEvent d fun n G =>
        ∀ s bstar : ℝ, Native192.base d s → Native192.turn d s bstar →
          (∀ b : ℝ, bstar+(d:ℝ)^(-0.24:ℝ) ≤ b → b ≤ log 1.05 →
            NativeRates.pair G (exp b) d (fun y =>
              |y-Native192.drop d s b| ≤ η d*Native192.drop d s b+τ n)) ∧
          ∀ b : ℝ, 0 ≤ b → b ≤ log 1.05 →
            let δ := if b ≤ 5*log (log d)/log d then (d:ℝ)^(-0.2405:ℝ) else (d:ℝ)^(-2*c)
            NativeRates.pair G (exp b) d (fun y =>
              Native192.drop d s b - C*(d:ℝ)^(-0.302:ℝ) - τ n ≤ y ∧
                y ≤ Native192.drop d s (b+δ)+3*δ*max (b-bstar+δ) 0+τ n)

theorem barrierBounds : BarrierBounds := theorem192_semantic_proved

-- I.1: for every fixed compact activity interval, both observables are
-- controlled on one graph event, followed by the coefficient and all
-- maximum independent starts statements.
def CompactIntervals : Prop :=
  (∀ B : ℝ, 1 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    Native11.graphEvent d fun _ G => ∀ z : ℝ, 1 ≤ z → z ≤ B →
      NativeRates.pair G z d (fun y =>
        |y-log d*log ((1+z)^2/(4*z))| ≤ C*(1+log z*log (log d)))) ∧
  (∀ z : ℝ, 1 < z → ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    Native11.graphEvent d fun _ G =>
      NativeRates.pair G z d (fun y => |y/log d-log ((1+z)^2/(4*z))| ≤ ε)) ∧
  (∀ z : ℝ, 1 < z → ∀ r : ℝ, 0 < r → r < log ((1+z)^2/(4*z)) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, Native11.graphEvent d fun n G =>
      ∀ X : State G, (∀ Y : State G, Y.val.card ≤ X.val.card) →
        1-exp (-c*((n:ℝ)/d)*log d) ≤ Native12.distance G z ⌈exp (r*((n:ℝ)/d)*log d)⌉₊ X)

theorem compactIntervals : CompactIntervals := theorem201_semantic_proved

end
end HC_RRG
#print axioms HC_RRG.barrierBounds
#print axioms HC_RRG.compactIntervals
