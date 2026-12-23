import Transition.Variation
import Mathlib.Analysis.BoundedVariation
namespace Transition
open Real Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
variable {S : Type} [Fintype S] {m : S → ℝ} {n : ℝ} {F : ℝ → ℝ}

/-- An attained envelope, with no smooth dependence of maximizers on b. -/
def Active (m : S → ℝ) (F : ℝ → ℝ) (b : ℝ) (f e : S → ℝ) : Prop :=
  (∀ x, 0 ≤ e x) ∧ (∀ t, 0 < spread m f t) ∧ (∀ t, 0 < tilt m e t) ∧
  F b = trial m f e b ∧ ∀ t, trial m f e t ≤ F t

theorem envelope_lip (hn : 0 ≤ n) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ n)
    (hz : ∀ t, 0 < tilt m (fun _ => 1) t) (ha : ∀ b, ∃ f e, Active m F b f e) :
    LipschitzWith ⟨2*n+1,by positivity⟩ F := by
  have h (b c : ℝ) : F b - F c ≤ (2*n+1)*|b-c| := by
    obtain ⟨f,e,he,hf,hg,hb,hc⟩ := ha b
    rw [hb]
    exact (sub_le_sub_left (hc c) _).trans (trial_compare hm f e he b c hz hf hg)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro b c
  rw [Real.dist_eq, Real.dist_eq,abs_le]
  have k := h c b
  rw [abs_sub_comm] at k
  exact ⟨by change -( (2*n+1)*|b-c|) ≤ _; linarith,h b c⟩

theorem envelope_ae (hn : 0 ≤ n) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ n)
    (hz : ∀ t, 0 < tilt m (fun _ => 1) t) (ha : ∀ b, ∃ f e, Active m F b f e) :
    ∀ᵐ b : ℝ, ∀ f e, Active m F b f e → tilt m f b = 0 →
      deriv F b = occ m (fun x => (f x)^2) b - occ m e b - 1 := by
  filter_upwards [(envelope_lip hn hm hz ha).ae_differentiableAt_real] with b hb f e h hc
  obtain ⟨_,hf,hg,hc',hle⟩ := h
  have h2 := hf b
  simp [spread,hc] at h2
  exact derivative_sandwich m f e F b _ (hz b) hc h2 (hg b) hc' (Eventually.of_forall hle)
    hb.hasDerivAt

theorem truncation_ae {K : ℝ≥0} (hf : LipschitzWith K F) (a : ℝ) :
    ∀ᵐ b : ℝ, deriv (fun y => max (F y) a) b =
      if a < F b then deriv F b else 0 := by
  filter_upwards [(hf.max_const a).ae_differentiableAt_real] with b hb
  split
  · next h =>
      have eq : (fun y => max (F y) a) =ᶠ[𝓝 b] F := by
        filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
        exact max_eq_left (le_of_lt hy)
      exact eq.deriv_eq
  · next h =>
      have hl : IsLocalMin (fun y => max (F y) a) b := by
        apply Eventually.of_forall
        intro y
        change max (F b) a ≤ max (F y) a
        rw [max_eq_right (le_of_not_gt h)]
        exact le_max_right _ _
      exact hl.hasDerivAt_eq_zero hb.hasDerivAt
end
end Transition
