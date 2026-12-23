import Transition.BarrierWidth

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {d : ℕ} {s b x l r : ℝ}

theorem ValleyRoots.inside (h : ValleyRoots d s b l r) (hx : x ∈ Ioc (0:ℝ) 0.09)
    (hneg : slope d s x b < 0) : x ∈ Ioo l r := by
  constructor
  · rcases lt_trichotomy x l with hl|e|hl
    · exact False.elim ((h.pos x hx (Or.inl hl)).not_le hneg.le)
    · rw [e,h.left] at hneg; linarith
    exact hl
  · rcases lt_trichotomy r x with hr|e|hr
    · exact False.elim ((h.pos x hx (Or.inr hr)).not_le hneg.le)
    · rw [← e,h.right] at hneg; linarith
    exact hr

theorem ValleyRoots.wider {t u w : ℝ} (h : ValleyRoots d s b l r)
    (h' : ValleyRoots d s t u w) (hl : 100000000 ≤ L d)
    (hs : 1.99 * L d ≤ s) (hb : 0 ≤ b) (ht : t ≤ 0.1) (hbt : b < t) :
    u < l ∧ r < w ∧ Real.log (r/l) < Real.log (w/u) := by
  have hp : 0 < L d := by linarith
  have he (x) (hx : x ∈ Ioc (0:ℝ) 0.09) (hz : slope d s x b = 0) :
      x ∈ Ioo u w := by
    have h1 := slope_upper_shift hl hs hb (sub_pos.mpr hbt) (by linarith) hx
    rw [add_sub_cancel] at h1
    exact h'.inside hx (by linarith [mul_pos hp (sub_pos.mpr hbt)])
  have ha := (he l ⟨h.lo,(h.lr.trans h.hi).le⟩ h.left).1
  have hc := (he r ⟨h.lo.trans h.lr,h.hi.le⟩ h.right).2
  refine ⟨ha,hc,Real.log_lt_log (div_pos (h.lo.trans h.lr) h.lo) ?_⟩
  rw [div_lt_div_iff₀ h.lo h'.lo]
  exact mul_lt_mul hc ha.le h'.lo (h'.lo.trans h'.lr).le

variable {S A B V R T : ℕ → ℝ}

theorem zoom_sides (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, ZoomBox d (S d) (B d) (A d) (V d))
    (hr : ∀ᶠ d in atTop, ValleyRoots d (S d) (B d+V d) (T d) (R d)) :
    Tendsto (fun d => (A d-T d)/zoom d (V d)) atTop (𝓝 1) ∧
    Tendsto (fun d => (R d-A d)/zoom d (V d)) atTop (𝓝 1) := by
  have htest (y : ℝ) (hy : y ∈ Icc (-4:ℝ) 4) (hy' : y^2 < 1) :
      ∀ᶠ d in atTop, A d+zoom d (V d)*y ∈ Ioo (T d) (R d) := by
    filter_upwards [hc,hr,(zoom_point_limit hv hc hy).eventually
      (lt_mem_nhds (sub_pos.mpr hy'))] with d p q t
    apply q.inside (zoom_point p hy)
    change 0 < 2/(L d * V d)*(-slope d (S d) (A d + zoom d (V d)*y) (B d+V d)) at t
    exact neg_pos.mp (pos_of_mul_pos_right t
      (div_nonneg (by norm_num) (mul_pos p.pos p.hv).le))
  have hout (y : ℝ) (hy : y ∈ Icc (-4:ℝ) 4) (hy' : 1 < y^2) :
      ∀ᶠ d in atTop, A d+zoom d (V d)*y ∉ Ioo (T d) (R d) := by
    filter_upwards [hc,hr,(zoom_point_limit hv hc hy).eventually
      (gt_mem_nhds (sub_neg.mpr hy'))] with d p q t
    intro hx
    have hp := p.pos
    have hu := p.hv
    unfold zoomSlope at t
    exact t.not_le (mul_nonneg (by positivity) (neg_nonneg.mpr (q.neg _ hx).le))
  have hz : ∀ᶠ d in atTop, 0 < zoom d (V d) := by
    filter_upwards [hc] with d p
    have hp := p.pos
    have hu := p.hv
    unfold zoom
    positivity
  have lower (x : ℝ) (hx : x < 1) : ∀ᶠ d in atTop,
      x < (A d-T d)/zoom d (V d) ∧ x < (R d-A d)/zoom d (V d) := by
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hx zero_lt_one)
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hy
    filter_upwards [hz,htest (-y) ⟨by linarith,by linarith⟩ (by nlinarith),
      htest y ⟨by linarith,by linarith⟩ (by nlinarith)] with d p q t
    constructor <;> rw [lt_div_iff₀ p] <;> linarith [q.1,t.2,mul_lt_mul_of_pos_right h1 p]
  have upper (x : ℝ) (hx : 1 < x) : ∀ᶠ d in atTop,
      (A d-T d)/zoom d (V d) < x ∧ (R d-A d)/zoom d (V d) < x := by
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx (by norm_num : (1:ℝ)<4))
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hy'
    filter_upwards [hz,hout (-y) ⟨by linarith,by linarith⟩ (by nlinarith),
      hout y ⟨by linarith,by linarith⟩ (by nlinarith),htest 0 ⟨by norm_num,by norm_num⟩
        (by norm_num)] with d p q t u
    have h3 : A d+zoom d (V d)*(-y) ≤ T d := le_of_not_gt fun he =>
      q ⟨he,by nlinarith [u.2]⟩
    have h4 : R d ≤ A d+zoom d (V d)*y := le_of_not_gt fun he =>
      t ⟨by nlinarith [u.1],he⟩
    constructor <;> rw [div_lt_iff₀ p] <;> linarith [mul_lt_mul_of_pos_right h1 p]
  exact ⟨tendsto_order.mpr ⟨fun x hx => (lower x hx).mono fun _ h => h.1,
    fun x hx => (upper x hx).mono fun _ h => h.1⟩,
    tendsto_order.mpr ⟨fun x hx => (lower x hx).mono fun _ h => h.2,
    fun x hx => (upper x hx).mono fun _ h => h.2⟩⟩
end
end Transition
