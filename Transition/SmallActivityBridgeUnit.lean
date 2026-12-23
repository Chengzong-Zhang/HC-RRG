import Transition.SmallActivityBridgeCuts
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}


theorem unit_of_small_K (hn : Tendsto n atTop atTop)
    (hv : ∀ᶠ i in atTop, DegreeLE (G i) d ∧ 0 < v i ∧ v i ≤ 1.05)
    (h : ∀ᶠ i in atTop, Legal (G i) (g i) ∧ E (G i) (RandomMark.uniform n v i) (g i) = 1 ∧
      K (G i) (RandomMark.uniform n v i) (g i) ≤ 1) :
    Closing.UnitAngular n G v g := by
  let u := RandomMark.uniform n v
  let C := 1.05*(d:ℝ) + 1.05*((d:ℝ)+1)
  have hb : ∀ᶠ i in atTop, birthEnergy (G i) (u i) (Angle.rad (G i) (u i) (g i)) +
      Angle.I (G i) (u i) (g i) ≤ C := by
    filter_upwards [hv,h] with i hi hg
    have hp (j) : 0 < u i j := hi.2.1
    have hu (j) : u i j ≤ 1.05 := hi.2.2
    refine (Angle.radial_bound (G i) _ (g i) hi.1 hp hu hg.1).trans ?_
    have ht := Amp.lower_bound (G i) _ (g i) hi.1 hp hu
    have he : E (G i) (u i) (g i) = 1 := hg.2.1
    have hk : K (G i) (u i) (g i) ≤ 1 := hg.2.2
    rw [he] at ht ⊢
    unfold C
    linarith only [ht,hk]
  refine ⟨⟨C,by unfold C;positivity,?_⟩,?_⟩
  · filter_upwards [hv,h,hb] with i hi hg h'
    have hp (j) : 0 < u i j := hi.2.1
    refine ⟨hg.1,hg.2.1,?_,Angle.I_nonneg _ _ _ hp,
      (le_add_of_nonneg_left (birthEnergy_nonneg _ _ hp _)).trans h'⟩
    change mean (hardCore (G i) (u i)) (fun X => Angle.rad (G i) (u i) (g i) X ^ 2) = 1
    simp only [Angle.rad_sq (G i) _ (g i) hp]
    exact (Amp.state_E _ _ _).symm.trans hg.2.1
  have ht : Tendsto (fun i => C / (n i:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn).inv_tendsto_atTop.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hv] with i hi
    exact div_nonneg (birthEnergy_nonneg _ _ (fun _ => hi.2.1) _) (Nat.cast_nonneg _)
  filter_upwards [hv,hb] with i hi h'
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right
    (Angle.I_nonneg _ _ _ (fun _ => hi.2.1))).trans h') (Nat.cast_nonneg _)

theorem unit_witness {m : ℕ} (J : Graph m) {z c : ℝ} (hz : 0 < z) {g : Field J}
    (hg : Legal J g) (hb : K J (fun _ => z) g < c * E J (fun _ => z) g) :
    ∃ h, Legal J h ∧ E J (fun _ => z) h = 1 ∧ K J (fun _ => z) h < c := by
  let w := fun _ : Fin m => z
  have hne : g ≠ 0 := by
    intro he
    rw [he,show (0 : Field J) = (0:ℝ) • g by rw [zero_smul],scale_E,scale_K] at hb
    norm_num at hb
  have hp := E_pos J w (fun _ => hz) hne
  let t := (√(E J w g))⁻¹
  have ht : t^2 * E J w g = 1 := by
    rw [show t = (√(E J w g))⁻¹ from rfl,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨t • g,fun j X hj => by simp [hg j X hj],(scale_E J w g t).trans ht,?_⟩
  rw [scale_K]
  have hh := mul_lt_mul_of_pos_left hb (by unfold t;positivity : 0 < t^2)
  rw [mul_left_comm,show t^2 * E J (fun _ => z) g = 1 from ht,mul_one] at hh
  exact hh
end
end Transition.Bridge

#print axioms Transition.Bridge.unit_of_small_K
#print axioms Transition.Bridge.unit_witness