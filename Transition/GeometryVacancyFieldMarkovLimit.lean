import Transition.GeometryVacancyFieldMarkovRead
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}
variable {w : V} {b : Forward N} {hl : 0 ≤ l} {φ : ℕ → ℕ}

def spinBit (w : V) (ω : V → Bool) := if ω w then (1:ℝ) else 0

def MarginalLimit (b : Forward N) (w : V) (hl : 0 ≤ l) (ν : Measure (V → Bool))
    (q : ℝ) (R : ℕ → ℕ) :=
  ∀ᵐ ω ∂ν, ∀ i, Tendsto
    (fun k => Band.coord (ballStar l hl (b.ball hl w (R k) ω)) i) atTop (𝓝 q)

theorem child_limit (h : MarginalLimit b w hl ν q R) (hq : q < 1) (i : Fin d) :
    ∀ᵐ ω ∂ν, Tendsto (fun k => (childBranch l hl (b.ball hl w (R k) ω) i).p)
      atTop (𝓝 (transfer q)) := by
  filter_upwards [h] with ω hω
  let y := fun k => ballStar l hl (b.ball hl w (R k) ω)
  have hs : Tendsto (fun k => (y k).1) atTop (𝓝 q) := hω none
  have ht : Tendsto (fun k => (y k).2 i) atTop (𝓝 q) := hω (some i)
  apply (ht.div (hs.const_sub 1) (sub_pos.mpr hq).ne').congr'
  filter_upwards [hs.eventually (gt_mem_nhds hq)] with k hk
  change (y k).2 i/(1-(y k).1) = _
  rw [div_eq_iff (sub_pos.mpr hk).ne',mul_comm]
  exact attached_child hl _ i

theorem marginal_test (h : GibbsBalls b ν l hl) (ha : MarginalLimit b w hl ν q R)
    (hq : q < 1) (i : Fin d)
    (f : ∀ k, BallState d (depthType d (R k)) → ℝ)
    (hf : ∀ k, OtherBranches i (f k)) (hu : ∀ k y, 0 ≤ f k y ∧ f k y ≤ 1) :
    Tendsto (fun k => ∫ ω, edgeTest q i (f k) (b.obs w (R k) ω) ∂ν) atTop (𝓝 0) := by
  let Y := fun k ω => ∑ s, ballLaw l hl (b.ball hl w (R k) ω) s*edgeTest q i (f k) s
  have hm (k) : Measurable (Y k) :=
    Finset.measurable_sum univ fun s _ =>
      (((h w (R k)).measurable s).mono (outside_sub _) le_rfl).mul measurable_const
  have hb (k) (ω) : ‖Y k ω‖ ≤
      |(childBranch l hl (b.ball hl w (R k) ω) i).p-transfer q| := by
    unfold Y
    rw [Real.norm_eq_abs,ball_test hl _ i _ (hf k),abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ball_test_range hl _ _ (hu k))
  have hh : Tendsto (fun k => ∫ ω, Y k ω ∂ν) atTop (𝓝 (∫ _ω, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1+|transfer q|)
      (fun k => (hm k).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro k
      apply Eventually.of_forall
      intro ω
      refine (hb k ω).trans ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
      have hz := (childBranch l hl (b.ball hl w (R k) ω) i).range
      rw [abs_of_nonneg hz.1]
      exact hz.2
    · filter_upwards [child_limit ha hq i] with ω hw
      apply squeeze_zero_norm (fun k => hb k ω)
      simpa only [sub_self,abs_zero] using (hw.sub_const (transfer q)).abs
  rw [integral_zero] at hh
  apply hh.congr
  intro k
  simpa only [Y,mul_one] using (h w (R k)).test (edgeTest q i (f k)) (fun _ => 1)
    measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)

end
end Transition.Field
#print axioms Transition.Field.marginal_test

