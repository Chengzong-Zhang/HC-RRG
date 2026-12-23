import Transition.SmallActivityBridgeSite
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

structure Reversible (N : V → Fin d → V) (ν : Measure (Record V)) (l : ℝ) : Prop where
  positive : 0 < l
  consistent : ∀ᵐ x ∂ν, Consistent N x
  db : ∀ o, MeasureDB N o ν l

omit [Countable V] in
theorem square_norm (x : Vector ν) : ‖x‖^2 = ∫ t, x t ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,realized_inner (x:=x) (z:=x) EventuallyEq.rfl EventuallyEq.rfl]
  simp only [sq]

omit [Countable V] in
theorem site_sq (N : V → Fin d → V) (o : V) (hl : 0 < l) (f : Record V → ℝ) (x : Record V) :
    site N o l f x ^ 2 ≤ site N o l (fun t => f t ^ 2) x := by
  have h := chance_unit N o hl x
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2))
    (sq_nonneg (f (shift o x) - f x)) using 1
  unfold site
  ring

namespace Reversible
variable (h : Reversible N ν l) (o : V)

include h in
theorem site_le (x : Vector ν) :
    MemLp (site N o l x) 2 ν ∧ (∫ t, site N o l x t ^ 2 ∂ν) ≤ ‖x‖^2 := by
  have hx := (Lp.stronglyMeasurable x).measurable
  have hs : Measurable (site N o l x) :=
    hx.add (chance_continuous.measurable.mul ((hx.comp (shift_continuous o).measurable).sub hx))
  have hi := (memLp_two_iff_integrable_sq (Lp.memLp x).1).mp (Lp.memLp x)
  obtain ⟨hi',he⟩ := (h.db o).site_integral h.positive h.consistent (hx.pow_const 2) hi
  have hi₂ : Integrable (fun t => site N o l x t ^ 2) ν := by
    apply hi'.mono' (hs.pow_const 2).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact site_sq N o h.positive x t
  exact ⟨(memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr hi₂,
    (integral_mono hi₂ hi' (site_sq N o h.positive x)).trans_eq (he.trans (square_norm x).symm)⟩

def action (x : Vector ν) : Vector ν := (h.site_le o x).1.toLp _

theorem action_spec (x : Vector ν) : (h.action o x : Record V → ℝ) =ᵐ[ν] site N o l x :=
  (h.site_le o x).1.coeFn_toLp

theorem action_le (x : Vector ν) : ‖h.action o x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [square_norm]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.site_le o x).2
  filter_upwards [h.action_spec o x] with t ht
  rw [ht]

def operator : Vector ν →L[ℝ] Vector ν :=
  LinearMap.mkContinuous
    { toFun := h.action o
      map_add' := by
        intro x z
        apply Lp.ext
        filter_upwards [h.action_spec o (x+z),Lp.coeFn_add (h.action o x) (h.action o z),
          h.action_spec o x,h.action_spec o z,Lp.coeFn_add x z,
          (h.db o).toggles h.positive h.consistent (Lp.coeFn_add x z)] with t ht ht' hx hz ha hb
        simp only [ht,ht',Pi.add_apply,hx,hz,site,ha,hb]
        ring
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [h.action_spec o (c • x),Lp.coeFn_smul c (h.action o x),
          h.action_spec o x,Lp.coeFn_smul c x,
          (h.db o).toggles h.positive h.consistent (Lp.coeFn_smul c x)] with t ht ht' hx ha hb
        simp only [RingHom.id_apply,ht,ht',Pi.smul_apply,hx,site,ha,hb,smul_eq_mul]
        ring }
    1 (fun x => by rw [one_mul];exact h.action_le o x)

theorem operator_spec (x : Vector ν) :
    (h.operator o x : Record V → ℝ) =ᵐ[ν] site N o l x := h.action_spec o x

theorem operator_le (x : Vector ν) : ‖h.operator o x‖ ≤ ‖x‖ := h.action_le o x

end Reversible
end
end Transition.Table
#print axioms Transition.Table.Reversible.operator_le