import Transition.SmallActivityBridgeLp
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν : Measure (Record V)} {C : ℝ} {y : ℕ → ℝ} {l : ℝ}
variable [Countable V]

theorem MeasureDB.integrable_shift (h : MeasureDB N o ν l) (hl : 0 < l)
    (hc : ∀ᵐ x ∂ν, Consistent N x) {f : Record V → ℝ} (hf : Measurable f)
    (hi : Integrable f ν) : Integrable (fun x => f (shift o x)) ν := by
  have hm := (shift_continuous o).measurable
  have h₁ : IntegrableOn (fun x => f (shift o x)) (freeSet N o) ν := by
    apply (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp
    rw [← integrable_smul_measure (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top,
      ← show ν.restrict (occupiedSet o) = _ from h]
    exact hi.restrict
  have h₂ : IntegrableOn (fun x => f (shift o x)) (occupiedSet o) ν := by
    apply (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp
    rw [h.reverse hc]
    exact hi.restrict.smul_measure ENNReal.ofReal_ne_top
  let A := freeSet N o ∪ occupiedSet o
  rw [← integrableOn_univ,← Set.union_compl_self A,integrableOn_union]
  refine ⟨integrableOn_union.mpr ⟨h₁,h₂⟩,hi.restrict.congr ?_⟩
  have hA : MeasurableSet A := (free_measurable N o).union (occupied_measurable o)
  apply (ae_restrict_iff' hA.compl).mpr
  filter_upwards [hc] with x hx h'
  rw [hx.blocked (fun ha => h' (Or.inr ha)) (fun ha => h' (Or.inl ha))]

def chance (N : V → Fin d → V) (o : V) (l : ℝ) (x : Record V) :=
  (flag o x + l * freeIndicator N o x)/(1+l)

def site (N : V → Fin d → V) (o : V) (l : ℝ) (f : Record V → ℝ) (x : Record V) :=
  f x + chance N o l x * (f (shift o x) - f x)

omit [Countable V] in
theorem chance_continuous : Continuous (chance N o l) :=
  ((flag_continuous o).add (continuous_const.mul (free_continuous N o))).div_const _

omit [Countable V] in
theorem chance_unit (N : V → Fin d → V) (o : V) {l : ℝ} (hl : 0 < l) (x : Record V) :
    0 ≤ chance N o l x ∧ chance N o l x ≤ 1 := by
  unfold chance flag freeIndicator
  split_ifs <;> constructor <;> first | positivity | rw [div_le_one (by positivity)]; linarith

theorem chance_integrable (N : V → Fin d → V) (o : V) {l : ℝ} (hl : 0 < l)
    {f : Record V → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => chance N o l x * f x) ν := by
  apply hf.mono ((chance_continuous.measurable.aestronglyMeasurable).mul hf.1)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (chance_unit _ _ hl _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (chance_unit _ _ hl _).2

theorem chance_integral (N : V → Fin d → V) (o : V) (l : ℝ)
    {f : Record V → ℝ} (hf : Integrable f ν) :
    (∫ x, chance N o l x * f x ∂ν) =
      ((∫ x, f x ∂ν.restrict (occupiedSet o)) +
      l * (∫ x, f x ∂ν.restrict (freeSet N o))) / (1+l) := by
  have h₁ := occupied_measurable o
  have h₂ := free_measurable N o
  rw [← integral_indicator h₁,← integral_indicator h₂,← integral_const_mul,
    ← integral_add (hf.indicator h₁) ((hf.indicator h₂).const_mul _),← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : legal N o x <;> by_cases h' : x.1 o [] = true <;>
    simp [chance,flag,freeIndicator,Set.indicator,occupiedSet,freeSet,h,h'] <;> ring

theorem MeasureDB.site_integral (h : MeasureDB N o ν l) (hl : 0 < l)
    (hc : ∀ᵐ x ∂ν, Consistent N x) {f : Record V → ℝ} (hf : Measurable f)
    (hi : Integrable f ν) : Integrable (site N o l f) ν ∧
      (∫ x, site N o l f x ∂ν) = ∫ x, f x ∂ν := by
  have hs := h.integrable_shift hl hc hf hi
  have h₁ := chance_integrable N o hl hs
  have h₂ := chance_integrable N o hl hi
  have he : site N o l f = fun x =>
      f x + (chance N o l x * f (shift o x) - chance N o l x * f x) := by
    funext x;rw [site,mul_sub]
  rw [he]
  refine ⟨hi.add (h₁.sub h₂),?_⟩
  have hi' : Integrable (fun x => chance N o l x * f (shift o x) - chance N o l x * f x) ν := h₁.sub h₂
  dsimp only
  rw [integral_add hi hi',integral_sub h₁ h₂,
    chance_integral N o l hs,chance_integral N o l hi]
  have hm := (shift_continuous o).measurable
  have h₃ := h.reverse hc
  unfold MeasureDB at h
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,h₃,
      integral_smul_measure,← integral_map hm.aemeasurable hf.aestronglyMeasurable,h,
      integral_smul_measure,ENNReal.toReal_ofReal hl.le,smul_eq_mul,smul_eq_mul]
  ring
end
end Transition.Table
#print axioms Transition.Table.MeasureDB.site_integral