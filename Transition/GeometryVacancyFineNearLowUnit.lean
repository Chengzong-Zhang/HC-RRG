import Transition.GeometryVacancyFineNearCutoff
import Transition.GeometryVacancyFineNearLowCompact
import Transition.SmallActivityBridgeUnit
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical Local Amp
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 1600000
variable {m d : ℕ} {x ε : ℝ} (F : Graph m)


def lowRate (d : ℕ) (ε : ℝ) (m : ℕ) :=
  (m:ℝ)⁻¹ + (2*(d:ℝ)/m)^2 * (3*m+1.05*d) / ε

theorem rate_zero (d : ℕ) (ε : ℝ) : Tendsto (lowRate d ε) atTop (𝓝 0) := by
  have t : Tendsto (fun i : ℕ => (i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have h := t.add (((t.const_mul 3).add ((t.pow 2).const_mul (1.05*(d:ℝ)))).const_mul
    ((2*(d:ℝ))^2) |>.div_const ε)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hp : (0:ℝ) < i := Nat.cast_pos.mpr hi
  unfold lowRate
  congr 2
  field_simp
  ring

theorem unit_low_rate (hm : 0 < m) (hd : DegreeLE F d) (hx : exp x ≤ 1.05)
    {f : State F → ℝ} (hn : normSq (Transition.law F (exp x)) f = 1)
    (heig : ∀ X, step (heatBath F (exp x)) f X = (1-gap F (exp x))*f X)
    {r : ℝ} (ht : clockScale (V:=Fin m) x * gap F (exp x) ≤ r) (hr : r ≤ 1) (hε : 0 < ε)
    (hbad : ε < weight F x (gradientEnvelope F x f) (fun X => fraction d X < L d+0.25)) :
    ∃ g, Legal F g ∧ E F (fun _ => exp x) g = 1 ∧ Local.K F (fun _ => exp x) g ≤ r + (2*(d:ℝ)/m)^2 * (3*m+1.05*d)/ε ∧
      Low d (Angle.rad F (fun _ => exp x) g) := by
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let γ := (m:ℝ)*(1+exp x)*gap F (exp x)
  have hgap : 0 < gap F (exp x) := by
    rw [Small.gap_bridge]
    exact gap_positive_general F (exp_pos x)
  have hγ : 0 < γ := mul_pos (by positivity) hgap
  rw [clockScale,Fintype.card_fin] at ht
  have hsmall : γ ≤ 1 := ht.trans hr
  have he := birth_eigen_of_heatBath F (δ:=gap F (exp x)) (exp_pos x) f heig
  have hD : birthEnergy F (fun _ => exp x) f = γ := by
    rw [← generator_diagonal F _ (fun _ => exp_pos _)]
    calc
      _ = γ*normSq (Transition.law F (exp x)) f := by
        unfold normSq mean
        rw [mul_sum]
        apply sum_congr rfl
        intro X _
        dsimp only
        rw [he]
        unfold γ Transition.law
        ring
      _ = _ := by rw [hn,mul_one]

  let u := fun _ : Fin m => exp x
  let k := times F (cutoff F d) (birthGradient F f)
  have hE : ε*γ ≤ E F u k :=
    (mul_le_mul_of_nonneg_right hbad.le hγ.le).trans (cutoff_energy F d f hγ)
  have hp := (mul_pos hε hγ).trans_le hE
  have hK : Local.K F u k ≤ (r + (2*(d:ℝ)/m)^2 * (3*m+1.05*d)/ε) * E F u k := by
    refine (cutoff_K F hd hx f he hn hD hγ hsmall).trans ?_
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ht hp.le) ?_
    let z := (2*(d:ℝ)/m)^2*(3*m+1.05*d)
    have h' := mul_le_mul_of_nonneg_left hE (by unfold z; positivity : 0 ≤ z/ε)
    rw [← mul_assoc,div_mul_cancel₀ _ hε.ne'] at h'
    exact h'
  let a := (√(E F u k))⁻¹
  have ha : a^2 * E F u k = 1 := by
    unfold a
    rw [inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨a • k,fun i X h => by simp [k,times,birthGradient,h],(Local.scale_E F u k a).trans ha,?_,?_⟩
  · rw [Local.scale_K]
    have hh := mul_le_mul_of_nonneg_left hK (sq_nonneg a)
    rw [mul_left_comm,ha,mul_one] at hh
    exact hh
  intro X hX
  have hc : cutoff F d X = 0 := by
    unfold cutoff ramp
    rw [max_eq_left (by linarith only [hX]),min_eq_right zero_le_one]
  simp [Angle.rad,Q,Amp.mass,k,times,hc]

theorem unit_low (hm : 0 < m) (hd : DegreeLE F d) (hx : exp x ≤ 1.05)
    {f : State F → ℝ} (h : Mode d F x f) (hε : 0 < ε)
    (hbad : ε < weight F x (gradientEnvelope F x f) (fun X => fraction d X < L d+0.25)) :
    ∃ g, Legal F g ∧ E F (fun _ => exp x) g = 1 ∧ Local.K F (fun _ => exp x) g ≤ lowRate d ε m ∧
      Low d (Angle.rad F (fun _ => exp x) g) := by
  exact unit_low_rate F hm hd hx h.norm h.eigen h.tiny.le
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) hε hbad

end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.unit_low
#print axioms Transition.Field.Fine.Refined.rate_zero
