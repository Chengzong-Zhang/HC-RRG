import Transition.SmallActivityBridgeConsistent
import Transition.SmallActivityBridgeBalance
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open MeasureTheory
variable {d : ℕ} {N : V → Fin d → V} {o : V}
  {ν : Measure (Record V)} {l : ℝ} {x : Record V}

theorem Consistent.blocked (h : Consistent N x) (ho : x ∉ occupiedSet o)
    (hb : x ∉ freeSet N o) : shift o x = x := by
  have h₀ : x.1 o [] = false := Bool.eq_false_iff.mpr ho
  have h₁ : (shift o x).1 o [] = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    apply hb
    apply (free_eq N o x).mp
    exact (h.spin [] o).symm.trans ((flag_eq _ _).mpr ht)
  apply h.lists [o] []
  intro i hi
  obtain rfl : i = o := by simpa using hi
  exact h₁.trans h₀.symm

theorem Consistent.legal_support (h : Consistent N x) (ho : ¬legal N o x) : x.2 o [] = 0 := by
  have hs : freeIndicator N o x * x.2 o [] = x.2 o [] := h.support [] o
  rw [freeIndicator,if_neg ho,zero_mul] at hs
  exact hs.symm

variable [Countable V]

theorem MeasureDB.reverse (h : MeasureDB N o ν l) (hc : ∀ᵐ x ∂ν, Consistent N x) :
    (ν.restrict (occupiedSet o)).map (shift o) = ENNReal.ofReal l • ν.restrict (freeSet N o) := by
  have hm := (shift_continuous o).measurable
  have he : (shift o ∘ shift o) =ᵐ[ν.restrict (freeSet N o)] id :=
    ae_restrict_of_ae (hc.mono fun x hx => hx.involution [] o)
  unfold MeasureDB at h
  rw [h,Measure.map_smul,Measure.map_map hm hm,Measure.map_congr he,Measure.map_id]

theorem MeasureDB.toggles (h : MeasureDB N o ν l) (hl : 0 < l)
    (hc : ∀ᵐ x ∂ν, Consistent N x) {P : Record V → Prop}
    (ha : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂ν, P (shift o x) := by
  have hm := (shift_continuous o).measurable
  have h₁ : ∀ᵐ x ∂ν.restrict (freeSet N o), P (shift o x) := by
    apply ae_of_ae_map hm.aemeasurable
    rw [← Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr hl).ne',← show
      ν.restrict (occupiedSet o) = _ from h]
    exact ae_restrict_of_ae ha
  have h₂ : ∀ᵐ x ∂ν.restrict (occupiedSet o), P (shift o x) := by
    apply ae_of_ae_map hm.aemeasurable
    rw [h.reverse hc]
    exact Measure.ae_smul_measure (ae_restrict_of_ae ha) _
  filter_upwards [ha,hc,(ae_restrict_iff' (free_measurable N o)).mp h₁,
    (ae_restrict_iff' (occupied_measurable o)).mp h₂] with x hx hc' h₁ h₂
  by_cases h₃ : x ∈ freeSet N o
  · exact h₁ h₃
  by_cases h₄ : x ∈ occupiedSet o
  · exact h₂ h₄
  rw [hc'.blocked h₄ h₃]
  exact hx

theorem finite_toggles (h : ∀ i, MeasureDB N i ν l) (hl : 0 < l)
    (hc : ∀ᵐ x ∂ν, Consistent N x) {P : Record V → Prop}
    (ha : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂ν, ∀ L, P (after L x) := by
  apply ae_all_iff.mpr
  intro L
  induction L with
  | nil => exact ha
  | cons i L ih => exact (h i).toggles hl hc (P:=fun x => P (after L x)) ih
end
end Transition.Table
#print axioms Transition.Table.finite_toggles