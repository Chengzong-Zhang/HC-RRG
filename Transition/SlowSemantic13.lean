import Transition.BarrierSemantic192

namespace Transition
open Classical P8Hardcore Finset Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

namespace Native13

def powerLaw : Prop :=
  ∀ s b₁ v : ℕ → ℝ, (∀ᶠ d in atTop, Native192.base d (s d) ∧
    Native192.turn d (s d) (b₁ d) ∧ (d:ℝ)^(-0.24:ℝ) ≤ v d) →
      Tendsto (fun d : ℕ => Real.log d * v d) atTop (𝓝 0) →
      Tendsto (fun d => Native192.drop d (s d) (b₁ d + v d) /
        (Real.sqrt (Real.log d) * (v d)^(1.5:ℝ))) atTop (𝓝 (4/3))

theorem powerLaw_of (h : ThreeHalves) : powerLaw := by
  intro s b₁ v hh hl
  exact h s b₁ v (hh.mono fun _ hd =>
    ⟨hd.1,Relaxed.Native51.critical_one.mp hd.2.1,hd.2.2⟩) hl

variable {n : ℕ} (G : Graph n)

def arbitraryKernel (d : ℕ) (b₁ K c c' : ℝ) :=
  ∀ v : ℝ, K * ((d:ℝ)^(-(1/3):ℝ) * (Real.log d)^(-(2/3):ℝ)) ≤ v →
    v ≤ 0.01/Real.log d → ∀ b : ℝ, b₁+v ≤ b →
    let w := literalMass G (exp b)
    let r := c * ((n:ℝ)/d) * (Real.sqrt (Real.log d) * v^(1.5:ℝ))
    ∀ P : State G → State G → ℝ,
      (∀ X Y, 0 ≤ P X Y) → (∀ X, ∑ Y, P X Y = 1) →
      (∀ Y, ∑ X, w X * P X Y = w Y) →
      (∀ X Y, 0 < P X Y →
        (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
          c' * Real.sqrt (v/Real.log d) * ((n:ℝ)/d)) →
      (∀ t : ℕ, (∀ X, Relaxed.Native51.tv P w t X ≤ 1/4) → exp r ≤ (t:ℝ)) ∧
      ((∀ X Y, w X * P X Y = w Y * P Y X) → Relaxed.Native51.poincare P w ≤ exp (-r))

theorem arbitraryKernel_of {d : ℕ} {b₁ K c c' : ℝ}
    (h : SlowWindow G d b₁ K c c') : arbitraryKernel G d b₁ K c c' := by
  intro v hl hu b hb
  rw [literal_law]
  dsimp only
  intro P h₀ h₁ h₂ h₃
  obtain ⟨ht,hg⟩ := h v hl hu b hb P ⟨h₀,h₁⟩ (funext h₂) h₃
  refine ⟨ht,?_⟩
  rw [← neg_mul,← neg_mul]
  exact hg

end Native13

/-- All hitting times satisfying the TV requirement are bounded below, including
for nonmixing stationary kernels. Only the gap statement requires reversibility. -/
def Theorem13Semantic : Prop :=
  Native192.thresholds ∧ Native13.powerLaw ∧ ∃ K c c' : ℝ, 0 < K ∧ 0 < c ∧ 0 < c' ∧
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
      ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ Native11.graphEvent d fun n G =>
        ∀ s b₁, Native192.base d s → Native192.turn d s b₁ →
          Native13.arbitraryKernel G d b₁ K c c' ∧
          Native192.sharp G d s b₁ (η d) (τ n)

theorem theorem13_semantic_of (root : Theorem13) : Theorem13Semantic := by
  obtain ⟨ht,hp,K,c,c',hK,hc,hc',η,hη,h⟩ := root
  refine ⟨Native192.thresholds_of ht,Native13.powerLaw_of hp,K,c,c',hK,hc,hc',η,hη,?_⟩
  filter_upwards [h] with d hd
  obtain ⟨τ,hτ,hG⟩ := hd
  refine ⟨τ,hτ,Native11.graphEvent_mono hG ?_⟩
  intro n G hg s b₁ hs hb
  obtain ⟨hk,hm⟩ := hg s b₁ hs (Relaxed.Native51.critical_one.mp hb)
  exact ⟨Native13.arbitraryKernel_of G hk,Native192.sharp_of G hm⟩

end
end Transition

#print axioms Transition.theorem13_semantic_of
