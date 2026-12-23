import Transition.TableConditional
import Transition.SmallActivityBridgeDoubleFree
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

variable {z w : V} {t : Record V}

theorem Perfect.far (hx : Perfect N t) (hz : z ≠ w) (hf : ∀ i, z ≠ N w i) :
    legal N w (shift z t) ↔ legal N w t := by
  have hh (u) (he : z ≠ u) : (shift z t).1 u [] = t.1 u [] := hx.valid.fixed [] z u he
  simp only [legal,hh w hz,hh _ (hf _)]

theorem Perfect.same (hx : Perfect N t) (hz : z ≠ w) (hf : ∀ i, z ≠ N w i) :
    (shift w (shift z t)).1 w [] = (shift w t).1 w [] := by
  rw [Bool.eq_iff_iff,(hx.step z).flips,hx.flips]
  exact hx.far hz hf

theorem Perfect.commute (hx : Perfect N t) (hN : TreePorts T N) (hz : z ≠ w) (hn : ¬ T.Adj z w) :
    shift w (shift z t) = shift z (shift w t) := by
  let S := ({z,w} : Set V)
  have hz' : z ∈ S := by simp [S]
  have hw' : w ∈ S := by simp [S]
  apply hx.unique ((Moves.step hz' _).trans (Moves.step hw' _))
    ((Moves.step hw' _).trans (Moves.step hz' _))
  intro i hi
  rcases (show i = z ∨ i = w by simpa [S] using hi) with rfl|rfl
  · exact ((hx.step _).fixed (Moves.step (Set.mem_singleton _) _) (show i ∉ ({w} : Set V) from hz)).trans
      (hx.same hz.symm (fun j he => hn (he.symm ▸ hN.adj i j))).symm
  exact (hx.same hz (fun j he => hn (he.symm ▸ (hN.adj i j).symm))).trans
    ((hx.step _).fixed (Moves.step (Set.mem_singleton _) _) (show i ∉ ({z} : Set V) from hz.symm)).symm

variable [Countable V] [IsProbabilityMeasure ν]
namespace Reversible
variable (hr : Reversible N ν l)
include hr
theorem site_fixed (hN : TreePorts T N) (hi : FixedOn ν D f)
    (hw : ∀ z ∈ D, z ≠ w ∧ ¬ T.Adj z w) : FixedOn ν D (site N w l f) := by
  have h : ∀ᵐ t ∂ν, Perfect N t := finite_toggles hr.db hr.positive hr.consistent hr.consistent
  intro z hz
  obtain ⟨hz',hn⟩ := hw z hz
  filter_upwards [h,hi z hz,(hr.db w).toggles hr.positive hr.consistent (hi z hz)] with t ht he he'
  have h₁ : (shift z t).1 w [] = t.1 w [] := ht.valid.fixed [] z w hz'
  have h₂ := ht.far hz' (fun j he => hn (he.symm ▸ (hN.adj w j).symm))
  simp only [site,he,ht.commute hN hz' hn,he',chance,flag,h₁,freeIndicator,h₂]

theorem proj_fixed_across (hN : TreePorts T N) (hf : MemLp f 2 ν) (hm : Measurable f)
    (hi : ∀ᵐ t ∂ν, f (shift w t) = f t)
    (hw : ∀ z ∈ D, z ≠ w ∧ ¬ T.Adj z w) : ∀ᵐ t ∂ν, proj ν D f (shift w t) = proj ν D f t := by
  let x := conditional hf D
  let y := hr.operator w x
  have hx : FixedOn ν D x := fun i hi => (hr.fixed_iff _ _).mp (hr.conditional_fixed hf hi)
  have hy : FixedOn ν D y := by
    intro z hz
    filter_upwards [hr.operator_spec w x,(hr.db z).toggles hr.positive hr.consistent
      (hr.operator_spec w x),hr.site_fixed hN hx hw z hz] with t ht ht' he
    exact (ht'.trans he).trans ht.symm
  have hh : ⟪x,y⟫_ℝ = ⟪x,x⟫_ℝ := by
    rw [realized_inner (conditional_coe hf D) (x:=x) (z:=y) EventuallyEq.rfl,
      realized_inner (conditional_coe hf D) (x:=x) (z:=x) EventuallyEq.rfl,
      proj_inner hf (Lp.memLp y) (Lp.stronglyMeasurable y).measurable hy,
      proj_inner hf (Lp.memLp x) (Lp.stronglyMeasurable x).measurable hx]
    refine Eq.trans ?_ ((hr.db w).site_integral hr.positive hr.consistent
      (hm.mul (Lp.stronglyMeasurable x).measurable) (hf.integrable_mul (Lp.memLp x))).2
    apply integral_congr_ae
    filter_upwards [hr.operator_spec w x,hi] with t ht he
    change _ * hr.operator w x t = _
    simp only [ht,site,he,Pi.mul_apply]
    ring
  have hxy : y = x := by
    have hle : ‖y‖ ≤ ‖x‖ := hr.operator_le w x
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,hh,real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖x-y‖,norm_sub_sq_real x y,hh,real_inner_self_eq_norm_sq x,
      pow_le_pow_left₀ (norm_nonneg y) hle 2]
  have he := (hr.fixed_iff w x).mp hxy
  filter_upwards [he,conditional_coe hf D,(hr.db w).toggles hr.positive hr.consistent
    (conditional_coe hf D)] with t h h' h''
  exact (h''.symm.trans h).trans h'
end Reversible
end
end Transition.Table
#print axioms Transition.Table.Reversible.proj_fixed_across
