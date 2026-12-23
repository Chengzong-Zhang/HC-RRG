import Transition.GeometryScale
import Transition.GeometryMin

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

structure Critical (d : ℕ) (s b a : ℝ) : Prop where
  hd : 0 < d
  hl : 100000000 ≤ L d
  hs : Scale d s
  hb : Turn d s b
  ha : a ∈ Icc (1/L d) (4/L d)
  hz : slope d s a b = 0
  hx : slopeX s a b = 0

variable {d : ℕ} {s b a : ℝ}

theorem Critical.pos (h : Critical d s b a) : 0 < L d := by linarith [h.hl]

theorem Critical.positive (h : Critical d s b a) : 0 < a := by
  have hp := h.pos
  exact (by positivity : 0 < 1/L d).trans_le h.ha.1

theorem critical_exists (hd : 0 < d) (hl : 100000000 ≤ L d)
    (hs : Scale d s) (hb : Turn d s b) : ∃ a, Critical d s b a := by
  obtain ⟨a,ha,hz⟩ := hb.2.2.2
  obtain ⟨hlo,hhi,_⟩ := scale_sandwich hd hl hs
  exact ⟨a,hd,hl,hs,hb,ha,hz,turn_stationary hl hlo hhi hb ha hz⟩

variable {A B S : ℕ → ℝ}

theorem logisticD_cont : Continuous logisticD :=
  continuous_iff_continuousAt.mpr fun x => (logisticD_hasDeriv x).continuousAt

theorem logisticDD_cont : Continuous logisticDD :=
  logisticD_cont.mul (continuous_const.sub (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun x => (logistic_hasDeriv x).continuousAt)))

theorem critical_zero (hc : ∀ᶠ d in atTop, Critical d (S d) (B d) (A d)) :
    Tendsto A atTop (𝓝 0) := by
  have ht : Tendsto (fun d => 4 / L d) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using geom_inv.const_mul 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' geom_inv ht
  · filter_upwards [hc] with d h using h.ha.1
  · filter_upwards [hc] with d h using h.ha.2

theorem critical_center (hc : ∀ᶠ d in atTop, Critical d (S d) (B d) (A d)) :
    Tendsto (fun d => L d * A d) atTop (𝓝 2) := by
  have hs := scale_limit (hc.mono fun _ h => h.hs)
  have hb := turn_limit (hc.mono fun _ h => ⟨h.hs,h.hb⟩)
  have hh := (logisticD_cont.tendsto _).comp (hb.sub (critical_zero hc))
  have hz : logisticD (0-0) = 1/4 := by norm_num [logisticD,h]
  have ht := (hs.mul hh).sub geom_inv
  rw [hz,show (2:ℝ)*(1/4)-0 = 2⁻¹ by norm_num] at ht
  have hw := ht.inv₀ (by norm_num)
  rw [inv_inv] at hw
  refine hw.congr' ?_
  filter_upwards [hc] with d h
  have hx := h.hx
  unfold slopeX at hx
  change (S d / L d * logisticD (B d - A d) - 1/L d)⁻¹ = L d * A d
  rw [show S d / L d * logisticD (B d - A d) - 1/L d =
    (S d * logisticD (B d - A d) - 1) / L d by ring,
    show S d * logisticD (B d - A d) - 1 = (A d)⁻¹ by linarith,inv_div,div_inv_eq_mul]

end
end Transition
