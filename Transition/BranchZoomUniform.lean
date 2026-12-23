import Transition.BarrierPoint
namespace Transition
noncomputable section
open Classical Real Filter Set
open scoped Topology
set_option maxHeartbeats 1200000
variable {V S A B R T Y : ℕ → ℝ} {M : ℝ}

theorem zoom_bounded_mul (hu : ∀ᶠ d in atTop, |Y d| ≤ M)
    (ht : Tendsto T atTop (𝓝 0)) : Tendsto (fun d => Y d * T d) atTop (𝓝 0) := by
  have ha := ht.abs.const_mul M
  rw [abs_zero,mul_zero] at ha
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ha.neg : Tendsto (fun d => -(M*|T d|)) atTop (𝓝 0)) ha
  · filter_upwards [hu] with d hd
    exact (abs_le.mp (show |Y d*T d| ≤ M*|T d| from
      (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))).1
  · filter_upwards [hu] with d hd
    exact (le_abs_self _).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))

theorem zoom_range (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, Critical d (S d) (B d) (A d)) (_hM : 0 ≤ M) :
    ∀ᶠ d in atTop, ∀ y : ℝ, |y| ≤ M →
      A d + zoom d (V d)*y ∈ Ioc (0:ℝ) 0.09 := by
  have hz := (zoom_small hv).abs.mul_const M
  rw [abs_zero,zero_mul] at hz
  filter_upwards [hc,(critical_center hc).eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2)),
      (critical_center hc).eventually (gt_mem_nhds (by norm_num : (2:ℝ)<3)),
      hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with d h h₁ h₂ h₃
  intro y hy
  have h₄ : |L d * zoom d (V d)*y| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) h₃
  obtain ⟨h₅,h₆⟩ := abs_lt.mp h₄
  constructor
  · apply pos_of_mul_pos_right _ h.pos.le
    linarith only [h₁,h₅]
  · apply le_of_mul_le_mul_left _ h.pos
    linarith only [h₂,h₆,h.hl]

/-- Taylor error vanishes even for a varying bounded coordinate. -/
theorem zoom_varying_limit (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, Critical d (S d) (B d) (A d))
    (hr : ∀ᶠ d in atTop, R d ∈ Icc (0:ℝ) 1)
    (ht : ∀ᶠ d in atTop, T d ∈ Icc (0:ℝ) 1)
    (hy : ∀ᶠ d in atTop, |Y d| ≤ M) :
    Tendsto (fun d => expanded d (S d) (B d) (A d) (V d) (Y d) (R d) (T d)
      - (1-(Y d)^2)) atTop (𝓝 0) := by
  have hs := scale_limit (hc.mono fun _ h => h.hs)
  have hb := turn_limit (hc.mono fun _ h => ⟨h.hs,h.hb⟩)
  have ha := critical_zero hc
  have hf : Tendsto (fun d => L d * (zoom d (V d)*Y d)) atTop (𝓝 0) := by
    exact (zoom_bounded_mul hy (zoom_small hv)).congr (fun d => by ring)
  have hd := geom_down hf
  have hu := (hb.add (geom_bounded_mul ht (geom_down hv))).sub (ha.add hd)
  have hw := hb.sub (ha.add (geom_bounded_mul hr hd))
  have h1 := (logisticD_cont.tendsto _).comp hu
  have h2 := (logisticDD_cont.tendsto _).comp hw
  have h3 : Tendsto (fun d => L d*(A d+R d*(zoom d (V d)*Y d))) atTop (𝓝 2) := by
    have hm := (critical_center hc).add (geom_bounded_mul hr hf)
    rw [add_zero] at hm
    refine hm.congr (fun d => ?_)
    ring
  have h4 := (tendsto_const_nhds (x := (1:ℝ))).div (h3.pow 2) (by norm_num)
  have hx := (((hs.mul h1).sub geom_inv).const_mul 2).sub_const 1
  have hz := ((h4.sub ((hs.mul geom_inv).mul h2)).const_mul 4).sub_const 1
  have he : 2*(2*logisticD (0+0-(0+0))-0)-1 = 0 := by norm_num [logisticD,h]
  have he' : 4*(1/(2:ℝ)^2-2*0*logisticDD (0-(0+0)))-1 = 0 := by ring
  rw [he] at hx
  rw [he'] at hz
  have hq := hx.sub (zoom_bounded_mul hy (zoom_bounded_mul hy hz))
  rw [sub_zero] at hq
  refine hq.congr (fun d => ?_)
  simp only [expanded,Function.comp_apply,Pi.div_apply]
  ring

theorem zoom_uniform_slope (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, Critical d (S d) (B d) (A d))
    (hp : ∀ᶠ d in atTop, 0 < V d) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ y : ℝ, |y| ≤ M →
      |zoomSlope d (S d) (B d) (A d) (V d) y - (1-y^2)| < ε := by
  let D := fun (d : ℕ) y => |zoomSlope d (S d) (B d) (A d) (V d) y - (1-y^2)|
  have pick (d : ℕ) : ∃ y, |y| ≤ M ∧ (D d y < ε → ∀ u, |u| ≤ M → D d u < ε) := by
    by_cases hh : ∀ u, |u| ≤ M → D d u < ε
    · exact ⟨0,by simpa using hM,fun _ => hh⟩
    push_neg at hh
    obtain ⟨y,hy,he⟩ := hh
    exact ⟨y,hy,fun hx => (not_lt.mpr he hx).elim⟩
  choose Y hy hY using pick
  have expand (d : ℕ) (h : Critical d (S d) (B d) (A d)) (h' : 0 < V d)
      (hx : 0 < A d + zoom d (V d)*Y d) :
      ∃ r t, r ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧
        zoomSlope d (S d) (B d) (A d) (V d) (Y d) =
          expanded d (S d) (B d) (A d) (V d) (Y d) r t := by
    obtain ⟨r,hr,he⟩ := slope_taylor h.positive hx h.hz h.hx
    obtain ⟨t,ht,he'⟩ := slope_shift d (S d) (A d+zoom d (V d)*Y d) (B d) (V d)
    refine ⟨r,t,hr,ht,?_⟩
    unfold zoomSlope expanded
    rw [he',he]
    exact zoom_algebra h.pos h' (zoom_sq h.pos h')
  choose! R T hRT using expand
  have hq := ((hc.and hp).and (zoom_range hv hc hM)).mono fun d h =>
    hRT d h.1.1 h.1.2 (h.2 _ (hy d)).1
  have hz := zoom_varying_limit hv hc (hq.mono fun _ h => h.1)
    (hq.mono fun _ h => h.2.1) (Eventually.of_forall hy)
  filter_upwards [hq,Metric.tendsto_nhds.mp hz ε hε] with d h hh
  apply hY d
  simpa only [D,h.2.2,Real.dist_eq,sub_zero] using hh

end
end Transition
#print axioms Transition.zoom_uniform_slope
