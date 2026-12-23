import Transition.SmallActivityUpper

namespace Transition.Small
open P8Hardcore Finset Real Filter
noncomputable section
open Classical
set_option maxHeartbeats 650000
attribute [local instance high] stateFintype
variable {n d : ℕ} (G : Graph n) {z C : ℝ}

theorem poincare_lsi [Nonempty (Fin n)] (hz : 0 < z)
    (hlsi : ∀ g, entropySq G z g ≤ C * birthEnergy G (fun _ => z) g)
    (f : State G → ℝ) :
    variance (law G z) f ≤ C * birthEnergy G (fun _ => z) f := by
  obtain ⟨X,_,hmin⟩ := exists_min_image univ f ⟨emptyState G,mem_univ _⟩
  let g Y := f Y - f X
  let μ := law G z
  have hμ := (thermal G hz).1
  have hnon (Y) : 0 ≤ g Y := sub_nonneg.mpr (hmin Y (mem_univ Y))
  have he : (fun Y => √((g Y)^2)) = g := funext fun Y => Real.sqrt_sq (hnon Y)
  have h := entropy_variance hμ (f:=fun Y => g Y ^ 2) (fun _ => sq_nonneg _)
  rw [he] at h
  have hb : birthEnergy G (fun _ => z) g = birthEnergy G (fun _ => z) f := by
    simp only [birthEnergy,g,sub_sub_sub_cancel_right]
  have hv : variance μ g = variance μ f := by
    have hmean : mean μ g = mean μ f - f X := by
      simp only [mean,g,mul_sub,sum_sub_distrib,← sum_mul,show ∑ Y, μ Y = 1 from hμ.2,one_mul]
    rw [variance,hmean]
    simp only [g,sub_sub_sub_cancel_right,variance]
  rw [← hv,← hb]
  exact h.trans ((entropy_bridge G z g).ge.trans (hlsi g))

theorem gap_lsi [Nonempty (Fin n)] (hz : 0 < z) (hz2 : z ≤ 2) (hc : 1 ≤ C)
    (hlsi : ∀ g, entropySq G z g ≤ C * birthEnergy G (fun _ => z) g) :
    1/(3*C)/n ≤ gap G z := by
  have hn : (0:ℝ) < n := by simpa using (Nat.cast_pos (α:=ℝ)).mpr (Fintype.card_pos (α:=Fin n))
  have hc0 := zero_lt_one.trans_le hc
  rw [gap_bridge]
  refine gap_of_poincare ⟨_, bit_var_pos G hz (Classical.arbitrary _)⟩ ?_
  intro f
  rw [dirichlet_heatBath G z hz,Fintype.card_fin]
  have hv := poincare_lsi G hz hlsi f
  have hb := birthEnergy_nonneg G (fun _ => z) (fun _ => hz) f
  rw [div_div,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (n:ℝ)*(1+z))
  have hw := mul_le_mul_of_nonneg_right hz2
    (mul_nonneg (mul_nonneg hc0.le hb) hn.le)
  linarith only [hu,hw]

theorem enlarge_lsi (hz : 0 < z) (hlsi : ∀ g, entropySq G z g ≤ C * birthEnergy G (fun _ => z) g)
    {D : ℝ} (hle : C ≤ D) (g : State G → ℝ) :
    entropySq G z g ≤ D * birthEnergy G (fun _ => z) g :=
  (hlsi g).trans (mul_le_mul_of_nonneg_right hle (birthEnergy_nonneg G _ (fun _ => hz) g))

end
end Transition.Small
