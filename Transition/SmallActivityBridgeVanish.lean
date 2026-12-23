import Transition.SmallActivityBridgeCover

namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem cover_error_vanish {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {D q e : ℕ → ℝ}
    (hd : Tendsto D atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (he : ∀ i, 0 ≤ e i) (M : ℝ) (R : ℕ)
    (h : ∀ t : ℝ, 0 < t → ∀ i, e i ≤
      2*(8*M^2*(D i/t+t)+8*M^2*R/(n i:ℝ)) + 2*(q i)^2) :
    Tendsto e atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun i => hb.trans_le (he i),?_⟩
  intro b hb
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun t : ℝ => 2*(8*M^2*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (ht0.const_mul (8*M^2)).const_mul 2
  obtain ⟨t,ht',ht''⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds hb))).exists
  have hR : Tendsto (fun i => 8*M^2*R/(n i:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn).inv_tendsto_atTop.const_mul (8*M^2*R))
  have hc := (((((hd.div_const t).add_const t).const_mul (8*M^2)).add hR).const_mul 2).add
    ((hq.pow 2).const_mul 2)
  simp only [zero_div,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hc
  exact (hc.eventually (gt_mem_nhds ht'')).mono fun i hi => (h t ht' i).trans_lt hi
end
end Transition.Empirical
#print axioms Transition.Empirical.cover_error_vanish