import Transition.GeometrySupport
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {V S A B : ℕ → ℝ}

theorem zoom_small (h : Tendsto (fun d => L d*V d) atTop (𝓝 0)) :
    Tendsto (fun d => L d * zoom d (V d)) atTop (𝓝 0) := by
  have ht := h.sqrt.const_mul 2
  rw [Real.sqrt_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [large_degree] with d hd
  unfold zoom
  rw [mul_div_cancel₀ _ (by linarith [hd.2] : L d ≠ 0)]

theorem geom_down {T : ℕ → ℝ} (h : Tendsto (fun d => L d*T d) atTop (𝓝 0)) :
    Tendsto T atTop (𝓝 0) := by
  have ht := geom_inv.mul h
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [large_degree] with d hd
  rw [← mul_assoc,div_mul_cancel₀ _ (by linarith [hd.2] : L d ≠ 0),one_mul]

theorem zoom_eventually (hc : ∀ᶠ d in atTop, Critical d (S d) (B d) (A d))
    (hv : ∀ᶠ d in atTop, 0 < V d) (h : Tendsto (fun d => L d*V d) atTop (𝓝 0)) :
    ∀ᶠ d in atTop, ZoomBox d (S d) (B d) (A d) (V d) := by
  have hb := (turn_limit (hc.mono fun _ p => ⟨p.hs,p.hb⟩)).add (geom_down h)
  have ha := critical_center hc
  have hz := zoom_small h
  filter_upwards [hc,hv,hb.eventually (gt_mem_nhds (show (0:ℝ)+0 < 0.1 by norm_num)),
    ha.eventually (lt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    ha.eventually (gt_mem_nhds (show (2:ℝ)<3 by norm_num)),
    hz.eventually (gt_mem_nhds (show (0:ℝ)<0.1 by norm_num))] with d p q r t u w
  refine ⟨p,q,le_of_lt r,?_,?_⟩
  · apply pos_of_mul_pos_right _ p.pos.le
    linarith
  · rw [le_div_iff₀ p.pos]; linarith

theorem geom_bounded_mul {U T : ℕ → ℝ} (hu : ∀ᶠ d in atTop, U d ∈ Icc (0:ℝ) 1)
    (ht : Tendsto T atTop (𝓝 0)) : Tendsto (fun d => U d * T d) atTop (𝓝 0) := by
  have ha := ht.abs
  rw [abs_zero] at ha
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ha.neg :
    Tendsto (fun d => -|T d|) atTop (𝓝 0)) ha
  · filter_upwards [hu] with d hd
    have e : |U d*T d| ≤ |T d| := by
      rw [abs_mul,abs_of_nonneg hd.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hd.2
    exact (abs_le.mp e).1
  · filter_upwards [hu] with d hd
    apply (le_abs_self _).trans
    rw [abs_mul,abs_of_nonneg hd.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hd.2
theorem zoom_point {d : ℕ} {s b a v y : ℝ} (hc : ZoomBox d s b a v)
    (hy : y ∈ Icc (-4:ℝ) 4) : a+zoom d v*y ∈ Ioc (0:ℝ) 0.09 := by
  have hp := hc.pos
  have hv := hc.hv
  have hz : 0 < zoom d v := by unfold zoom; positivity
  constructor
  · linarith [hc.left,mul_le_mul_of_nonneg_left hy.1 hz.le]
  · have he := hc.right.trans ((div_le_iff₀ hp).mpr (by linarith [hc.hl]) : 4/L d ≤ 0.09)
    linarith [mul_le_mul_of_nonneg_left hy.2 hz.le]

end
end Transition
