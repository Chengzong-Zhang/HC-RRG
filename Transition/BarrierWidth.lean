import Transition.BarrierProfile
import Transition.BarrierDerivative
import Transition.BarrierMatch
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {s b l r : ℝ}

theorem barrier_width (hr : ValleyRoots d s b l r) :
    HasDerivAt (barrier d s) (Real.log (r/l)) b := by
  let f := fun x : ℝ => -(x+s*h (b-x))
  have hd (x : ℝ) : HasDerivAt f (-slopeB s x b) x := by
    have hi := hasDerivAt_id' x
    have he := ((logistic_hasDeriv (b-x)).comp x (hi.const_sub b)).const_mul s
    convert (hi.add he).neg using 1
    unfold slopeB
    ring
  have hc : Continuous (fun x => -slopeB s x b) :=
    (continuous_const.sub (continuous_const.mul
      (logisticD_cont.comp (continuous_const.sub continuous_id)))).neg
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable l r)
  have he := width_integrand hr
  rw [hh] at he
  convert he using 1
  rw [Real.log_div (hr.lo.trans hr.lr).ne' hr.lo.ne']
  have h1 := hr.left
  have h2 := hr.right
  unfold slope at h1 h2
  unfold f
  linarith

theorem barrier_zero {a B : ℝ} (hc : Critical d s B a)
    (hb : 0 ≤ b) (hu : b ≤ B) : barrier d s b = 0 := by
  have hB : B ≤ 0.1 := by
    linarith [hc.hb.2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have hs := scale_sandwich hc.hd hc.hl hc.hs
  have hz : barrier d s B = 0 := by
    unfold barrier
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤0.09)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun x hx => max_eq_right (neg_nonpos.mpr (turn_nonneg hc.hl hs.1 hs.2.1 hc.hb hx))
  exact le_antisymm ((barrier_mono hc.hl hs.1 hb hu hB).trans_eq hz) (barrier_nonneg _ _ _)

def BarrierGeometry : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s B, Scale d s → Turn d s B →
  (∀ b, 0 ≤ b → b ≤ B → barrier d s b = 0) ∧
  ∀ b, B < b → b ≤ 0.05 →
    ∃ l r, ValleyRoots d s b l r ∧
      barrier d s b = layerProfile d s 1 l b - layerProfile d s 1 r b ∧
      HasDerivAt (barrier d s) (Real.log (r/l)) b

theorem barrier_geometry_proved : BarrierGeometry := by
  filter_upwards [large_degree] with d hd s B hs hB
  obtain ⟨a,ha⟩ := critical_exists hd.1 hd.2 hs hB
  refine ⟨fun _ h h' => barrier_zero ha h h',?_⟩
  intro b hb hu
  obtain ⟨l,r,hr⟩ := roots_exist ha (sub_pos.mpr hb) (by linarith)
  rw [add_sub_cancel] at hr
  exact ⟨l,r,hr,barrier_profile hr,barrier_width hr⟩
end
end Transition
#print axioms Transition.barrier_geometry_proved
