import Transition.BarrierCompare
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

/-- Both choices of shift and both insertion scales, uniformly on the
whole matching window. The small shift is used only where its actual
definition in terms of b selects it. -/
def RelativeBarrier : Prop :=
  ∀ c : ℝ, 0 < c → ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ d : ℕ in atTop, 0 ≤ η d ∧
      ∀ s b₁, Scale d s → Turn d s b₁ →
      ∀ b : ℝ, b₁ + power d (-0.24) ≤ b → b ≤ Real.log 1.05 →
        let H := barrier d s b
        let δ := shift d c b
        0 < H ∧ layerError d (b-b₁) ≤ η d * H ∧
        1 ≤ barrier d s (b+δ)/H ∧
        barrier d s (b+δ) + 3*δ*max (b-b₁+δ) 0 ≤ H + η d*H

theorem barrier_positive {d : ℕ} {s b a v : ℝ} (hc : Critical d s b a)
    (hv : 0 < v) (hu : b+v ≤ 0.1) : 0 < barrier d s (b+v) := by
  rcases le_total v (0.005/L d) with hs|hs
  · have hp := hc.pos
    exact lt_of_lt_of_le (by unfold height; positivity)
      (barrier_lower (zoom_window hc hv
        (hs.trans (div_le_div_of_nonneg_right (by norm_num) hc.pos.le))))
  · exact pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 0.00001).trans_le
      (barrier_floor hc hs hu)) hc.pos.le

theorem relative_barrier_proved : RelativeBarrier := by
  intro c hc
  have hlim : Tendsto (fun d => majorant d c) atTop (𝓝 0) :=
    neg_power_limit (by positivity : (0:ℝ) < min 0.0005 (2*c))
  refine ⟨fun d => budget d c,budget_limit hc,?_⟩
  filter_upwards [large_degree,eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp geom_log).eventually (eventually_ge_atTop 10),
    hlim.eventually (gt_mem_nhds (show (0:ℝ)<0.01 by norm_num))]
    with d hd h1 hlog hsmall
  refine ⟨budget_nonneg d c,?_⟩
  intro s b₁ hs hb b hlo hhi
  obtain ⟨a,ha⟩ := critical_exists hd.1 hd.2 hs hb
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hv : power d (-0.24) ≤ b-b₁ := by linarith
  have hv' : 0 < b-b₁ := lt_of_lt_of_le (by unfold power; positivity) hv
  have hb' : b ≤ 0.05 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have hu : b₁+(b-b₁) ≤ 0.1 := by linarith
  have he := barrier_positive ha hv' hu
  have hcost := shift_cost h1 ha hlog hv hu hc
  have herr := layer_cost h1 ha hv hu c
  rw [add_sub_cancel] at he herr
  simp only [add_sub_cancel] at hcost
  refine ⟨he,herr,(one_le_div he).mpr ?_,hcost⟩
  have hw : 0 < shift d c b := by unfold shift power; split <;> positivity
  exact barrier_mono hd.2 (scale_sandwich hd.1 hd.2 hs).1 (by linarith [hb.1])
    (by linarith) (by linarith [majorant_shift h1 c b])

end
end Transition
#print axioms Transition.relative_barrier_proved
