import Transition.RateHit

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ}
  {ν : Measure (V → Bool)} {S : Finset V} {g : (V → Bool) → ℝ}

theorem SingleSite.delete (hs : SingleSite N ν l) (ht : TreeShape a) (hl : 0 ≤ l)
    (x : ↑S → Bool) (h : Test S g) :
    (∫ s, hit x g s ∂ν) = ∫ s, hit (empty S) g s * W N l S x s ∂ν := by
  suffices ∀ k : ℕ, ∀ y : ↑S → Bool, occCount y = k → ∀ f, Test S f →
      (∫ s, hit y f s ∂ν) = ∫ s, hit (empty S) f s * W N l S y s ∂ν from
    this _ x rfl g h
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hy f hf
    by_cases h₀ : ∃ i, y i = true
    · obtain ⟨i,hi⟩ := h₀
      have hk : occCount (clear y i) < k := by rw [← hy,count_clear hi]; exact Nat.lt_succ_self _
      rw [hs.hit_clear ht hl hi hf,ih _ hk _ rfl _ (hf.mask N i y),← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      dsimp only
      rw [W_clear a hi]
      unfold hit mask
      split_ifs <;> ring
    · have he : y = empty S := funext fun i => Bool.eq_false_iff.mpr (fun hi => h₀ ⟨i,hi⟩)
      simp only [he,W_empty,mul_one]

variable [IsProbabilityMeasure ν]

theorem Test.integrable (h : Test S g) : Integrable g ν := by
  apply (integrable_const (μ:=ν) (1:ℝ)).mono' (h.1.mono (outside_sub _) le_rfl).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.2 s).1]; exact (h.2 s).2

theorem Test.hit_int (h : Test S g) (x : ↑S → Bool) : Integrable (hit x g) ν := by
  apply (integrable_const (μ:=ν) (1:ℝ)).mono' (h.hit_measurable x).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.hit_bounds x s).1]; exact (h.hit_bounds x s).2

theorem Test.product (h : Test S g) (hl : 0 ≤ l) (N : V → Fin d → V) (x : ↑S → Bool) :
    Test S (fun s => spec N l S s x * g s) := by
  refine ⟨(spec_measurable N l x).mul h.1,fun s => ?_⟩
  exact ⟨mul_nonneg (spec_range hl N x s).1 (h.2 s).1,
    (mul_le_of_le_one_right (spec_range hl N x s).1 (h.2 s).2).trans (spec_range hl N x s).2⟩

theorem Test.weight_int (h : Test S g) (hl : 0 ≤ l) (N : V → Fin d → V) (x : ↑S → Bool) :
    Integrable (fun s => hit (empty S) g s * W N l S x s) ν := by
  have hm := ((W_measurable N l x).mono (outside_sub _) le_rfl)
  apply (integrable_const (μ:=ν) (l^occCount x)).mono'
    ((h.hit_measurable (empty S)).mul hm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.hit_bounds _ s).1 (W_nonneg hl x s))]
  apply le_trans (mul_le_of_le_one_left (W_nonneg hl x s) (h.hit_bounds _ s).2)
  rw [W_eq]
  split
  · exact le_rfl
  · exact pow_nonneg hl _

theorem SingleSite.normalize (hs : SingleSite N ν l) (ht : TreeShape a) (hl : 0 ≤ l)
    (h : Test S g) :
    (∫ s, g s ∂ν) = ∫ s, hit (empty S) g s * (∑ y, W N l S y s) ∂ν := by
  have he (s : V → Bool) : g s = ∑ y : ↑S → Bool, hit y g s := by simp [hit]
  calc
    _ = ∫ s, ∑ y : ↑S → Bool, hit y g s ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := by
      simp_rw [mul_sum]
      rw [integral_finset_sum _ (fun y _ => h.hit_int y),
        integral_finset_sum _ (fun y _ => h.weight_int hl N y)]
      exact sum_congr rfl fun y _ => hs.delete ht hl y h

theorem SingleSite.configuration (hs : SingleSite N ν l) (ht : TreeShape a) (hl : 0 ≤ l)
    (h : Test S g) (x : ↑S → Bool) :
    (∫ s, spec N l S s x * g s ∂ν) = ∫ s, hit x g s ∂ν := by
  rw [hs.normalize ht hl (h.product hl N x),hs.delete ht hl x h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  unfold hit
  split
  · change W N l S x s / (∑ y, W N l S y s) * g s * _ = _
    rw [mul_right_comm,div_mul_cancel₀ _ (W_total hl N S s).ne',mul_comm]
  · simp

end
end Transition.Band
#print axioms Transition.Band.SingleSite.configuration
