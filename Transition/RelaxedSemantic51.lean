import Transition.RelaxedNative51
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore Native51
noncomputable section
open Classical

def native51Event (d n : ℕ) (G : Graph n) :=
  ∀ s, (0 < s ∧ Real.log (exp 1*d/s) = s/2) → ∀ v : ℝ, (d:ℝ)^(-0.2:ℝ) ≤ v →
    v ≤ 0.01/Real.log d →
    (∀ b z, critical d s 1 b → 0 < z → b+v ≤ Real.log z → z ≤ 1.05 → lower G d v z) ∧
    (∀ b z, critical d s 0 b → 0 < z → b+v ≤ Real.log z → z ≤ 1.05 → all_starts G d s v z)

def Theorem51Semantic : Prop :=
  ∀ᶠ d : ℕ in atTop,
    let x := Real.log d
    let u := Real.log x
    let scales := fun s : ℝ => 0 < s ∧ Real.log (exp 1*d/s) = s/2
    (∃! s, scales s) ∧
    (∀ s, scales s → (∀ σ : ℝ, σ = 0 ∨ σ = 1 →
      (∃! b, critical d s σ b) ∧
      ∀ b, critical d s σ b →
        |b - (4*u/x + (4*u^2+4*Real.log 2*(u-1)+4*(1-σ))/x^2)| ≤ 3000*u^3/x^3) ∧
      ∀ b c, critical d s 1 b → critical d s 0 c → b < c) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
      1 - ε ≤ ((univ.filter (fun G : RegularGraph d n => native51Event d n G.val)).card:ℝ) /
        Fintype.card (RegularGraph d n)

private theorem native_event_mono {n d : ℕ} {A B : Graph n → Prop}
    (h : ∀ G, A G → B G) :
    uniformProb d n A ≤ ((univ.filter (fun G : RegularGraph d n => B G.val)).card:ℝ) /
        Fintype.card (RegularGraph d n) := prob_mono h

set_option maxHeartbeats 450000 in
theorem theorem51_semantic_of (h : Theorem51) : Theorem51Semantic := by
  obtain ⟨ht,ho,hx,hp⟩ := h
  filter_upwards [ht,ho,hx,hp] with d h₁ h₂ h₃ h₄
  refine ⟨h₁.1,?_,?_⟩
  · intro s hs
    obtain ⟨h1,h0,he⟩ := h₂ s hs
    refine ⟨?_,fun b c hb hc => he b c (critical_one.mp hb) (Native51.critical_zero.mp hc)⟩
    intro σ hσ
    rcases hσ with rfl|rfl
    · refine ⟨by simpa only [Native51.critical_zero] using h0,fun b hb => ?_⟩
      exact h₃ s hs 0 b (Or.inr ⟨rfl,Native51.critical_zero.mp hb⟩)
    · refine ⟨by simpa only [critical_one] using h1,fun b hb => ?_⟩
      exact h₃ s hs 1 b (Or.inl ⟨rfl,critical_one.mp hb⟩)
  · intro ε hε
    obtain ⟨k,hk⟩ := h₄ ε hε
    refine ⟨k, fun n hn he hd => ?_⟩
    refine (hk n hn he hd).trans (native_event_mono (B:=native51Event d n) ?_)
    intro G hG s hs v hv hu
    obtain ⟨h1,h0⟩ := hG s hs v hv hu
    constructor
    · intro b z hb hz hmin hmax
      exact lower_of G v hz (h1 b (critical_one.mp hb) (Real.log z) hmin (Real.log_le_log hz hmax))
    · intro b z hb hz hmin hmax
      exact starts_of G v hz (h0 b (Native51.critical_zero.mp hb) (Real.log z) hmin (Real.log_le_log hz hmax))

theorem theorem51_semantic_proved : Theorem51Semantic := theorem51_semantic_of theorem51_proved

end
end Transition.Relaxed

#print axioms Transition.Relaxed.theorem51_semantic_proved
