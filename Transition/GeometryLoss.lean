import Transition.GeometryStrip
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

theorem layerProfile_sigma (d : ℕ) (s σ b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => layerProfile d s σ y b) (sigmaSlope d s σ b x) x := by
  have ht : HasDerivAt soft (h (b-x)) (b-x) :=
    ((Real.hasDerivAt_exp (b-x)).const_add 1).log (by positivity)
  have hi := hasDerivAt_id' x
  have he := hi.mul ((Real.hasDerivAt_log hx.ne').const_sub (1+L d))
  have hf := (((ht.comp x (hi.const_sub b)).sub_const (soft b)).const_mul s)
  have hg := ((hi.pow 2).const_mul σ).div_const 2
  convert ((he.add (hi.mul_const b)).sub hg).add hf using 1
  unfold sigmaSlope slope
  field_simp
  <;> ring

theorem strip_loss {d : ℕ} {s σ b a v x t : ℝ} (hc : SigmaCenter d s σ b a)
    (hv : 0 < v) (hu : v ≤ 0.01/L d) (ht : b+v ≤ t) (ht' : t ≤ Real.log 1.05)
    (hx : x ∈ Icc (a-stripRadius d v) a) :
    layerProfile d s σ x t + height d v / 40 ≤
      layerProfile d s σ (a-2*stripRadius d v) t := by
  have hp : 0 < L d := by linarith [hc.hl]
  have hw : 0 < stripRadius d v := by unfold stripRadius; positivity
  have h1 : a-2*stripRadius d v < x := by linarith [hx.1]
  have hd (y : ℝ) (hy : y ∈ Icc (a-2*stripRadius d v) x) :
      HasDerivAt (fun u => layerProfile d s σ u t) (sigmaSlope d s σ t y) y :=
    layerProfile_sigma _ _ _ _ (strip_slope hc hv hu ht ht' ⟨hy.1,hy.2.trans hx.2⟩).1
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ (sigmaSlope d s σ t) h1
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  rw [eq_div_iff (sub_pos.mpr h1).ne'] at he
  have h2 := (strip_slope hc hv hu ht ht' ⟨hy.1.le,hy.2.le.trans hx.2⟩).2
  have h3 : stripRadius d v ≤ x - (a-2*stripRadius d v) := by linarith [hx.1]
  have hh := mul_le_mul_of_nonneg_right h2 (sub_pos.mpr h1).le
  have ht2 := mul_le_mul_of_nonneg_left h3 (mul_pos hp hv).le
  have hrad := congrArg (L d*v*·) (stripRadius_zoom hp hv)
  linarith only [he,hh,ht2,hrad,zoom_height hp hv]

def StripProfileLoss : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s → ∀ σ b,
    (σ = 1 ∧ Turn d s b ∨ σ = 0 ∧ RelaxTurn d s b) →
    ∃ a, a ∈ Icc (1/L d) (4/L d) ∧ sigmaSlope d s σ b a = 0 ∧
    ∀ v, 0 < v → v ≤ 0.01/L d → ∀ t, b+v ≤ t → t ≤ Real.log 1.05 →
      let w := Real.sqrt (v/L d)/10
      (∀ x ∈ Icc (a-2*w) a, 0 < x ∧ sigmaSlope d s σ t x ≤ -(L d*v)/4) ∧
      ∀ x ∈ Icc (a-w) a, layerProfile d s σ x t + height d v / 40 ≤
        layerProfile d s σ (a-2*w) t

theorem strip_profile_loss_proved : StripProfileLoss := by
  filter_upwards [large_degree] with d hd s hs σ b hb
  obtain ⟨a,ha⟩ := sigma_exists hd.1 hd.2 hs hb
  exact ⟨a,ha.ha,ha.hz,fun v hv hu t ht ht' =>
    ⟨fun _ hx => strip_slope ha hv hu ht ht' hx,fun _ hx => strip_loss ha hv hu ht ht' hx⟩⟩

end
end Transition
#print axioms Transition.strip_profile_loss_proved
