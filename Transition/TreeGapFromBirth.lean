import Transition.SmallActivityGap

namespace Transition.Local
noncomputable section
open Classical P8Hardcore

attribute [local instance high] Small.stateFintype

/-- Convert a birth-energy Poincaré inequality to the discrete heat-bath
convention, keeping the cap and the number of vertices explicit. -/
theorem gap_of_birth_poincare {n : ℕ} (hn : 0 < n) (G : Graph n)
    {z cap C : ℝ} (hz : 0 < z) (hzcap : z ≤ cap) (hC : 0 < C)
    (hP : ∀ f : State G → ℝ, variance (hardCore G (fun _ => z)) f ≤
      C * birthEnergy G (fun _ => z) f) :
    1 / (C * (1 + cap)) / n ≤ gap G z := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcap : 0 < cap := hz.trans_le hzcap
  rw [Small.gap_bridge]
  refine gap_of_poincare ⟨_,Small.bit_var_pos G hz (Classical.arbitrary _)⟩ ?_
  intro f
  rw [dirichlet_heatBath G z hz, Fintype.card_fin, div_div, div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb := birthEnergy_nonneg G (fun _ => z) (fun _ => hz) f
  have hfirst := mul_le_mul_of_nonneg_right (hP f) (by positivity : 0 ≤ (n : ℝ)*(1+z))
  have hsecond := mul_le_mul_of_nonneg_right hzcap
    (mul_nonneg (mul_nonneg hC.le hb) hn'.le)
  linarith only [hfirst,hsecond]

end
end Transition.Local

#print axioms Transition.Local.gap_of_birth_poincare
