import Transition.GeometryAsymptotic
import Transition.BarrierLaw
import Transition.BarrierIntegrate
import Transition.BarrierBox

namespace Transition

noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology

private theorem width_bounds {d : ℕ} {s b a v l r : ℝ}
    (h : ZoomBox d s b a v) (hv : v ≤ 0.01/L d)
    (hr : ValleyRoots d s (b+v) l r) :
    √(L d*v)/20 ≤ Real.log (r/l) ∧ Real.log (r/l) ≤ 80*√(L d*v) := by
  have hp := h.pos
  have hpos := h.hv
  have hz : 0 < zoom d v := by unfold zoom; positivity
  have hLz : L d * zoom d v = 2*√(L d*v) := by
    unfold zoom
    rw [mul_div_cancel₀ _ hp.ne']
  have hq : √(L d*v) ≤ 0.1 := by
    nlinarith [Real.sq_sqrt (mul_pos hp hpos).le, (le_div_iff₀ hp).mp hv]
  have hbox : a+zoom d v*4 ≤ 0.09 := h.right.trans
    ((div_le_iff₀ hp).mpr (by linarith [h.hl]))
  have ha := h.positive
  have hneg (x : ℝ) (hx : x ∈ Icc a (a+zoom d v/10)) :
      x ∈ Ioo l r := by
    have hx' : x ∈ Ioc (0:ℝ) 0.09 :=
      ⟨ha.trans_le hx.1, hx.2.trans (by linarith)⟩
    have hs := slope_upper_shift h.hl (scale_sandwich h.hd h.hl h.hs).1 h.hb.1.le
      hpos h.hu hx'
    have h₁ : L d*(x-a) ≤ L d*zoom d v/10 := by
      linarith [mul_le_mul_of_nonneg_left hx.2 hp.le]
    have h₂ := pow_le_pow_left₀ (mul_nonneg hp.le (sub_nonneg.mpr hx.1)) h₁ 2
    rw [div_pow, zoom_sq hp hpos] at h₂
    exact hr.inside hx' (by linarith [turn_upper h.toCritical hx.1, mul_pos hp hpos])
  have hmid := hneg a ⟨le_rfl, by linarith⟩
  have hright := (hneg (a+zoom d v/10) ⟨by linarith, le_rfl⟩).2
  have hleft : a+zoom d v*(-4) ≤ l := by
    apply le_of_not_gt
    intro ht
    exact (not_lt_of_ge (turn_support h ⟨h.left, by linarith⟩ (Or.inl le_rfl)))
      (hr.neg _ ⟨ht, by linarith [hmid.2]⟩)
  have htop : r ≤ a+zoom d v*4 := by
    apply le_of_not_gt
    intro ht
    exact (not_lt_of_ge (turn_support h ⟨by linarith, hbox⟩ (Or.inr le_rfl)))
      (hr.neg _ ⟨by linarith [hmid.1], ht⟩)
  have hl : 0.2 ≤ L d * l := by
    linarith [mul_le_mul_of_nonneg_left hleft hp.le, (div_le_iff₀ hp).mp h.ha.1]
  have hu : L d * r ≤ 4 := by
    rw [mul_comm, ← le_div_iff₀ hp]
    exact htop.trans h.right
  have hgap₁ : √(L d*v)/5 ≤ L d*(r-l) := by
    linarith [mul_le_mul_of_nonneg_left hright.le hp.le,
      mul_le_mul_of_nonneg_left hmid.1.le hp.le]
  have hgap₂ : L d*(r-l) ≤ 16*√(L d*v) := by
    linarith [mul_le_mul_of_nonneg_left htop hp.le, mul_le_mul_of_nonneg_left hleft hp.le]
  have hl' := hr.lo
  have hr' := hr.lo.trans hr.lr
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hr' hl')
  have hhi := Real.log_le_sub_one_of_pos (div_pos hr' hl')
  rw [inv_div, ← div_self hr'.ne', ← sub_div] at hlo
  rw [← div_self hl'.ne', ← sub_div] at hhi
  have hlow : √(L d*v)/20 ≤ (L d*(r-l))/(L d*r) :=
    (le_div_iff₀ (mul_pos hp hr')).mpr (by
      linarith only [hgap₁, mul_le_mul_of_nonneg_left hu (show 0 ≤ √(L d*v)/20 by positivity)])
  have hhigh : (L d*(r-l))/(L d*l) ≤ 80*√(L d*v) :=
    (div_le_iff₀ (mul_pos hp hl')).mpr (by
      linarith only [hgap₂, mul_le_mul_of_nonneg_left hl (show 0 ≤ 80*√(L d*v) by positivity)])
  rw [mul_div_mul_left _ _ hp.ne'] at hlow hhigh
  exact ⟨hlow.trans hlo, hhi.trans hhigh⟩

def BarrierPowers : Prop :=
  ∀ᶠ d in atTop, ∀ s b, Scale d s → Turn d s b →
    ∀ v, 0 < v → v ≤ 0.01/L d →
      √(L d*v)/20 ≤ integralWidth d s (b+v) ∧
      integralWidth d s (b+v) ≤ 80*√(L d*v) ∧
      height d v / 20 ≤ barrier d s (b+v) ∧ barrier d s (b+v) ≤ 8*height d v

theorem barrier_powers_proved : BarrierPowers := by
  have ht : Tendsto (fun d => 20*(1/L d + Real.log (L d)/L d)) atTop (𝓝 0) := by
    simpa using (geom_inv.add geom_ll).const_mul 20
  have hsmall := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.04))
  filter_upwards [large_degree, hsmall] with d hd htd s b hs hb v hv hu
  obtain ⟨a, ha⟩ := critical_exists hd.1 hd.2 hs hb
  have hz := zoom_window ha hv hu
  obtain ⟨l, r, hr⟩ := roots_exist ha hv (by
    linarith [turn_bound hd.1 hd.2 hs hb, hu.trans ((div_le_iff₀ ha.pos).mpr
      (by linarith [hd.2]) : 0.01/L d ≤ 0.01)])
  have he := integralWidth_eq hd.1 hd.2 hs ⟨(add_pos ha.hb.1 hv).le, hz.hu⟩ hr
  rw [he]
  obtain ⟨hlo, hhi⟩ := width_bounds hz hu hr
  refine ⟨hlo, hhi, barrier_lower hz, ?_⟩
  have hh : 0 < height d v := by have := ha.pos; unfold height; positivity
  rw [← div_le_iff₀ hh, barrier_integral hz]
  have hab : (-4:ℝ) ≤ 4 := by norm_num
  have hi : IntervalIntegrable (fun y => max (zoomSlope d s b a v y) 0) volume (-4) 4 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (integrableOn_const (C := (1:ℝ)).mpr (Or.inr (by simp))).mono'
      (zoom_measurable d s b a v).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using zoom_bound hz hx
  have hmono := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun y hy => le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using zoom_bound hz hy))
  norm_num [intervalIntegral.integral_const] at hmono
  exact hmono

/-- Both normalized limits in the barrier asymptotics, for every positive
excess tending to zero on the logarithmic scale. -/
def BarrierAsymptotics : Prop :=
  ∀ (S B V : ℕ → ℝ),
    (∀ᶠ d in atTop, Scale d (S d) ∧ Turn d (S d) (B d) ∧ 0 < V d) →
    Tendsto (fun d => L d * V d) atTop (𝓝 0) →
    Tendsto (fun d => integralWidth d (S d) (B d+V d) / √(L d * V d))
      atTop (𝓝 2) ∧
    Tendsto (fun d => barrier d (S d) (B d+V d) / height d (V d))
      atTop (𝓝 (4/3))

theorem barrier_asymptotics_proved : BarrierAsymptotics := by
  intro S B V h hv
  choose! A ha using fun d (hd : 0 < d ∧ 100000000 ≤ L d)
    (hs : Scale d (S d) ∧ Turn d (S d) (B d) ∧ 0 < V d) =>
      critical_exists hd.1 hd.2 hs.1 hs.2.1
  have hc := (large_degree.and h).mono fun d hd => ha d hd.1 hd.2
  have hz := zoom_eventually hc (h.mono fun _ hd => hd.2.2) hv
  have hb := turn_limit (h.mono fun _ hd => ⟨hd.1, hd.2.1⟩)
  have hbv : Tendsto (fun d => B d + V d) atTop (𝓝 0) := by
    simpa only [add_zero] using hb.add (geom_down hv)
  have hsmall := hbv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.05))
  choose! l r hr using fun d (hd : ZoomBox d (S d) (B d) (A d) (V d))
    (hs : B d + V d < 0.05) => roots_exist hd.toCritical hd.hv hs.le
  have hroots := (hz.and hsmall).mono fun d hd => hr d hd.1 hd.2
  refine ⟨(width_limit hv hz hroots).congr' ?_, barrier_limit hv hz⟩
  filter_upwards [hz, hroots] with d hd hr
  have he := (integrated_speed hd.hd hd.hl hd.hs
    (b := B d + V d) ⟨(add_pos hd.hb.1 hd.hv).le, hd.hu⟩).1.unique (barrier_width hr)
  rw [he]

end
end Transition

#print axioms Transition.barrier_asymptotics_proved
#print axioms Transition.barrier_powers_proved
