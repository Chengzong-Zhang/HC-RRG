import Transition.CompactRateSemantic201

namespace Transition
open Classical P8Hardcore Finset Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

namespace Native192

def base (d : ℕ) (s : ℝ) := 0 < s ∧ Real.log (exp 1 * d / s) = s/2

def turn (d : ℕ) (s b : ℝ) := Relaxed.Native51.critical d s 1 b

def thresholds : Prop :=
  ∀ᶠ d : ℕ in atTop, (∃! s, base d s) ∧ ∀ s, base d s → ∃! b, turn d s b

theorem thresholds_of (h : Thresholds) : thresholds := by
  filter_upwards [h] with d hd
  refine ⟨hd.1,fun s hs => ?_⟩
  simpa only [turn,Relaxed.Native51.critical_one] using hd.2 s hs

def drop (d : ℕ) (s b : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..(0.09:ℝ),
    max (-(Real.log d - Real.log x + b - x - s * (exp (b-x) / (1+exp (b-x))))) 0

def displacement (d : ℕ) (c b : ℝ) :=
  if b ≤ 5 * Real.log (Real.log d) / Real.log d then
    (d:ℝ)^(-0.2405:ℝ) else (d:ℝ)^(-2*c)

variable {n : ℕ} (G : Graph n)

def sharp (d : ℕ) (s b₁ η τ : ℝ) :=
  ∀ b : ℝ, b₁ + (d:ℝ)^(-0.24:ℝ) ≤ b → b ≤ Real.log 1.05 →
    NativeRates.pair G (exp b) d (fun y => |y-drop d s b| ≤ η * drop d s b + τ)

theorem sharp_of {d : ℕ} {s b₁ η τ : ℝ} (h : Match G d s b₁ η τ) :
    sharp G d s b₁ η τ :=
  fun b h₁ h₂ => NativeRates.pair_of G (h b h₁ h₂)

def uniformBounds (d : ℕ) (s b₁ c C τ : ℝ) :=
  ∀ b : ℝ, 0 ≤ b → b ≤ Real.log 1.05 →
    let δ := displacement d c b
    NativeRates.pair G (exp b) d (fun y =>
      drop d s b - C * (d:ℝ)^(-0.302:ℝ) - τ ≤ y ∧
      y ≤ drop d s (b+δ) + 3*δ*max (b-b₁+δ) 0 + τ)

end Native192

/-- §19.2, retaining one finite-size error sequence for both observables,
both bounds, and all activities in each indicated interval. -/
def Theorem192Semantic : Prop :=
  Native192.thresholds ∧ ∃ c C : ℝ, 0 < c ∧ c < 0.01 ∧ 0 < C ∧
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
      ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ Native11.graphEvent d fun n G =>
        ∀ s b₁, Native192.base d s → Native192.turn d s b₁ →
          Native192.sharp G d s b₁ (η d) (τ n) ∧
          Native192.uniformBounds G d s b₁ c C (τ n)

theorem theorem192_semantic_of (root : Theorem192) : Theorem192Semantic := by
  obtain ⟨ht,c,C,hc,hc',hC,η,hη,h⟩ := root
  refine ⟨Native192.thresholds_of ht,c,C,hc,hc',hC,η,hη,?_⟩
  filter_upwards [h] with d hd
  obtain ⟨τ,hτ,hG⟩ := hd
  refine ⟨τ,hτ,Native11.graphEvent_mono hG ?_⟩
  intro n G hg s b₁ hs hb
  obtain ⟨hm,hb'⟩ := hg s b₁ hs (Relaxed.Native51.critical_one.mp hb)
  exact ⟨Native192.sharp_of G hm,fun b h₁ h₂ => NativeRates.pair_of G (hb' b h₁ h₂)⟩

end
end Transition

#print axioms Transition.theorem192_semantic_of
