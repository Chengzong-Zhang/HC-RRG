import Transition.GeometrySides
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {S A B V R T : ℕ → ℝ}

theorem width_limit (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, ZoomBox d (S d) (B d) (A d) (V d))
    (hr : ∀ᶠ d in atTop, ValleyRoots d (S d) (B d+V d) (T d) (R d)) :
    Tendsto (fun d => Real.log (R d/T d) / Real.sqrt (L d * V d)) atTop (𝓝 2) := by
  obtain ⟨ht,hu⟩ := zoom_sides hv hc hr
  let q := fun d => Real.sqrt (L d * V d)
  have ha := critical_center (hc.mono fun _ p => p.toCritical)
  have hz : ∀ᶠ d in atTop, 0 < zoom d (V d) := by
    filter_upwards [hc] with d p
    have hp := p.pos
    have hv' := p.hv
    unfold zoom
    positivity
  have hT : Tendsto (fun d => L d*T d) atTop (𝓝 2) := by
    have hm := ha.sub ((zoom_small hv).mul ht)
    rw [zero_mul,sub_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hz] with d p
    rw [mul_assoc,mul_div_cancel₀ _ p.ne']
    ring
  have hR : Tendsto (fun d => L d*R d) atTop (𝓝 2) := by
    have hm := ha.add ((zoom_small hv).mul hu)
    rw [zero_mul,add_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hz] with d p
    rw [mul_assoc,mul_div_cancel₀ _ p.ne']
    ring
  have hW : Tendsto (fun d => L d*(R d-T d)/q d) atTop (𝓝 4) := by
    have hm := (ht.add hu).const_mul 2
    rw [show (2:ℝ)*(1+1) = 4 by norm_num] at hm
    refine hm.congr' ?_
    filter_upwards [hc] with d p
    have hp := p.pos
    have hv' := p.hv
    unfold q zoom
    field_simp
    <;> ring
  have hl := hW.div hR (by norm_num)
  have hh := hW.div hT (by norm_num)
  rw [show (4:ℝ)/2 = 2 by norm_num] at hl hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
  · filter_upwards [hc,hr] with d p u
    have hp := p.pos
    have hv' := p.hv
    have ht' := u.lo
    have hr' := u.lo.trans u.lr
    have hq : 0 < q d := by unfold q; positivity
    have e : L d*(R d-T d)/q d/(L d*R d) = (1-(R d/T d)⁻¹)/q d := by
      field_simp
      <;> ring
    simp only [Pi.div_apply,e]
    exact div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos hr' ht')) hq.le
  · filter_upwards [hc,hr] with d p u
    have hp := p.pos
    have hv' := p.hv
    have ht' := u.lo
    have hr' := u.lo.trans u.lr
    have hq : 0 < q d := by unfold q; positivity
    have e : L d*(R d-T d)/q d/(L d*T d) = (R d/T d-1)/q d := by
      field_simp
      <;> ring
    simp only [Pi.div_apply,e]
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hr' ht')) hq.le

def WidthAsymptotic : Prop :=
  ∀ (S B V T R : ℕ → ℝ),
  (∀ᶠ d in atTop, Scale d (S d) ∧ Turn d (S d) (B d) ∧ 0 < V d ∧
    ValleyRoots d (S d) (B d+V d) (T d) (R d)) →
  Tendsto (fun d => L d*V d) atTop (𝓝 0) →
  Tendsto (fun d => Real.log (R d/T d) / Real.sqrt (L d*V d)) atTop (𝓝 2)

theorem width_asymptotic_proved : WidthAsymptotic := by
  intro S B V T R h hv
  choose! A ha using fun d (hd : 0 < d ∧ 100000000 ≤ L d)
    (hs : Scale d (S d) ∧ Turn d (S d) (B d)) =>
      critical_exists hd.1 hd.2 hs.1 hs.2
  have hc := (large_degree.and h).mono fun d hd => ha d hd.1 ⟨hd.2.1,hd.2.2.1⟩
  exact width_limit hv (zoom_eventually hc (h.mono fun _ p => p.2.2.1) hv)
    (h.mono fun _ p => p.2.2.2)

end
end Transition
#print axioms Transition.width_asymptotic_proved
