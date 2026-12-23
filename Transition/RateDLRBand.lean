import Transition.RateBalls

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory Empirical
variable {d : ℕ} {l : ℝ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {hl : 0 ≤ l}

/-- Centering the radius-r test at the root or one of its neighbors uses
only the radius-(r+1) port pattern. -/
def centered {r : ℕ} (i : Option (Fin d)) (a : PortPattern d (r+1)) : PortPattern d r :=
  match i with
  | none => restrictPorts r a
  | some j => atPort j a

theorem extend_decoder {R : ℕ → ℕ} (hr : Function.Injective R)
    (g : ∀ k, PortPattern d (R k) → ℝ) (hg : ∀ k y, 0 ≤ g k y ∧ g k y ≤ 1) :
    ∃ f : ∀ r, PortPattern d r → ℝ, (∀ r y, 0 ≤ f r y ∧ f r y ≤ 1) ∧
      ∀ k, f (R k) = g k := by
  let f := fun (r : ℕ) (y : PortPattern d r) =>
    if h : ∃ k, R k = r then g h.choose (h.choose_spec.symm ▸ y) else (0:ℝ)
  refine ⟨f,?_,?_⟩
  · intro r y
    unfold f
    split
    · exact hg _ _
    · exact ⟨le_rfl,zero_le_one⟩
  · intro k
    funext y
    have h : ∃ j, R j = R k := ⟨k,rfl⟩
    have he (j : ℕ) (hj : R j = R k) : g j (hj.symm ▸ y) = g k y := by
      have : j = k := hr hj
      subst j
      rfl
    unfold f
    rw [dif_pos h]
    exact he _ h.choose_spec

/-- Uniform finite-radius interpretation of the lower branch weights. -/
def LocalBranches (b : Balls ν d l hl) (a : ∀ r, Ω → PortPattern d r) :=
  ∃ R : ℕ → ℕ, StrictMono R ∧
  ∃ c : ∀ k, PortPattern d (R k) → @Ball d (b.A (2*k)) (b.fin (2*k)),
    ∀ k, ∀ᵐ ω ∂ν, ∀ i, b.branches (2*k) i ω =
      c k (centered i (a (R k+1) ω))

theorem LocalBranches.local_field {b : Balls ν d l hl} {a : ∀ r, Ω → PortPattern d r}
    (h : LocalBranches b a) :
    ∃ (R : ℕ → ℕ) (f : ∀ r, PortPattern d r → ℝ),
    (∀ r i, 0 ≤ f r i ∧ f r i ≤ 1) ∧
    ∀ k, ∀ᵐ ω ∂ν, b.field (2*k) ω = factorStar (f (R k)) (a (R k+1) ω) := by
  obtain ⟨R,hR,c,hc⟩ := h
  let g := fun (k : ℕ) (i : PortPattern d (R k)) =>
    letI := b.fin (2*k)
    (ballStar l hl (c k i)).1
  have hg (k : ℕ) (i : PortPattern d (R k)) : 0 ≤ g k i ∧ g k i ≤ 1 := by
    letI := b.fin (2*k)
    exact ball_range hl (c k i) none
  obtain ⟨f,hf,he⟩ := extend_decoder hR.injective g hg
  refine ⟨R,f,hf,?_⟩
  intro k
  letI := b.fin (2*k)
  filter_upwards [hc k] with ω hw
  have h₀ (i : Option (Fin d)) :
      b.eval (2*k) i ω = f (R k) (centered i (a (R k+1) ω)) := by
    rw [he]
    unfold Balls.eval
    simp only [readAt,show 2*k%2 = 0 by omega,if_true,hw]
    rfl
  exact Prod.ext (h₀ none) (funext (fun j => h₀ (some j)))

/-- All graph events are shared by every law, activity and admissible
choice of exterior kernels. -/
theorem finite_dlr_band (B : ℝ) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (Event d) ∧
    ∀ l : ℝ, 1 ≤ l → l ≤ B → ∀ (hl : 0 ≤ l)
      (n : ℕ → ℕ) (G : ∀ k, Graph (n k)),
    (∀ᶠ k in atTop, Event d (n k) (G k)) →
    ∀ ports : ∀ k, Fin (n k) → Fin d → Fin (n k), (∀ k, Ports (G k) (ports k)) →
    ∀ (X : ∀ k, State (G k)) (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω)
      [IsProbabilityMeasure ν] (a : ∀ r, Ω → PortPattern d r), PortLimit G ports X ν a →
    ∀ b : Balls ν d l hl, LocalBranches b a →
      L d-22*log (L d) ≤ d*(∫ ω, b.spin none ω ∂ν) ∧
      d*(∫ ω, b.spin none ω ∂ν) ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  filter_upwards [large_degree,rate_high_ready B,event_whp] with d hd r hh
  refine ⟨hh,?_⟩
  intro l hl₁ hlB hl n G hg ports hp X Ω _ ν _ a ha b hb
  obtain ⟨R,f,hf,hlocal⟩ := hb.local_field
  exact finite_ball_band hd.1 (by linarith [hd.2]) r hl₁ hlB hg ports hp X a ha b f hf R hlocal

end
end Transition.Band
#print axioms Transition.Band.finite_dlr_band
