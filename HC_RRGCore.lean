import Transition.PaperProof
import Transition.Windows
import Transition.RelaxedKernel

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

-- Independent transcription of the revised manuscript (lines 169–183).
def FixedActivities : Prop :=
  (∀ᶠ d : ℕ in atTop, ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
    Native11.graphEvent d (fun n G =>
      ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
        ∃ t : ℕ, Native11.mixingTimeAt G z ε t ∧
          a*n*Real.log (n/ε) ≤ t ∧ (t:ℝ) ≤ A*n*Real.log (n/ε))) ∧
  (∀ z : ℝ, 1 < z → ∀ r : ℝ, 0 < r → r < Real.log ((1+z)^2/(4*z)) →
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, Real.log ((1+z)^2/(4*z)) < R →
      ∀ᶠ d : ℕ in atTop, Native11.graphEvent d (fun n G =>
        let rate := (n:ℝ)/d*Real.log d
        (∀ X : State G, (∀ Y : State G, Y.val.card ≤ X.val.card) →
          1-Real.exp (-c*rate) ≤ Native11.tv G z X ⌈Real.exp (r*rate)⌉₊) ∧
        ∃ t : ℕ, Native11.mixingTimeAt G z (1/4) t ∧
          Real.exp (r*rate) ≤ t ∧ (t:ℝ) ≤ Real.exp (R*rate)))

theorem fixedActivities : FixedActivities := theorem11_semantic_proved

-- Revised 3.1, including the existence and uniqueness of its implicit threshold.
def RapidMixing : Prop :=
  Native192.thresholds ∧ ∀ᶠ d : ℕ in atTop, ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
    Native11.graphEvent d (fun n G =>
      ∀ s bstar : ℝ, Native192.base d s → Native192.turn d s bstar →
      ∀ b : ℝ, b ≤ bstar - (d:ℝ)^(-0.24:ℝ) →
        let z := Real.exp b
        (∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
          ∃ t : ℕ, Native12.mixing G z ε t ∧
            a*n*Real.log (n/ε) ≤ t ∧ (t:ℝ) ≤ A*n*Real.log (n/ε)) ∧
        a/n ≤ Native142.discrete G z ∧ Native142.discrete G z ≤ A/n ∧
        (1/(2*(d:ℝ)) ≤ z → Native12.functional G z A))

theorem rapidMixing : RapidMixing := by
  refine ⟨Native192.thresholds_of theorem12_proved.1, ?_⟩
  filter_upwards [theorem12_proved.2] with d hd
  obtain ⟨a,A,ha,hA,hG⟩ := hd
  refine ⟨a,A,ha,hA,Native11.graphEvent_mono hG ?_⟩
  intro n G hg s bstar hs hb
  exact Native12.simultaneous_of G hg s hs.1 hs.2 bstar hb


end
end HC_RRG
#print axioms HC_RRG.fixedActivities
#print axioms HC_RRG.rapidMixing
