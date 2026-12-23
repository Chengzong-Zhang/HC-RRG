import Transition.RelaxedLowerMesh
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical

theorem coarse_lower_of_fibers (h : CoarseFibers) : CoarseLower := by
  filter_upwards [large_degree,h,coarse_first_budget,coarse_second_budget,
    eventually_ge_atTop (1000:ℕ)] with d hd hf hc hs hu
  obtain ⟨s,ht,_⟩ := scale_exists_bounds hd.1 hd.2
  have hd' := hd.1
  have hη : power d (-0.302) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd') (by norm_num)
  have hup (σ : Bool) := lower_whp hu hd.2 ht
    (by unfold power; positivity : 0 < power d (-0.33))
    (by unfold power; positivity : 0 < power d (-0.302)) hη
    (by norm_num : (0:ℝ) ≤ 0.09) le_rfl hc
    (by unfold power; positivity : 0 < power d (-0.15)) hs (hf s ht σ)
  refine whp_pair (hup true) (hup false) ?_
  intro n _ G hg hm t hst σ
  rw [scale_unique hd' hst ht]
  cases σ
  · exact hm
  · exact hg

theorem fine_lower_of_fibers (h : FineFibers) : FineLower := by
  obtain ⟨B,hB,h⟩ := h
  have hb : 0 < B := by linarith
  refine ⟨B,60*B+1,hb,le_rfl,?_⟩
  filter_upwards [large_degree,h,ordered_thresholds,short_eta hb,
    eventually_ge_atTop (1000:ℕ)] with d hd hf ho hη hu
  obtain ⟨s,ht,_⟩ := scale_exists_bounds hd.1 hd.2
  obtain ⟨⟨b,hb₁,hb₂⟩,⟨c,hc₁,hc₂⟩,_⟩ := ho s ht
  have hd' := hd.1
  have hL : 0 < L d := by linarith [hd.2]
  have hz : 0 < zeta d := by unfold zeta; positivity
  have hJ : 5/L d ≤ 0.09 := (div_le_iff₀ hL).mpr (by linarith [hd.2])
  have hp (σ : Bool) : 0 < focus d σ := by
    unfold focus
    split <;> simp only [power,zeta] <;> positivity
  have hE (σ : Bool) : 2*focus d σ*(1+L d)+(60*B+1)*zeta d+zeta d ≤ (60*B+6)*zeta d := by
    unfold focus
    linarith [fine_rate hd' hd.2 σ]
  have hup (β : ℝ) (σ : Bool) (hβ : if σ then Turn d s β else RelaxTurn d s β) :=
    lower_whp hu hd.2 ht (hp σ) (by positivity : 0 < B*L d*zeta d) (by linarith)
      (by positivity : 0 ≤ 5/L d) hJ (fine_first_budget hd' hd.2 hB) hz
      (hE σ) (hf s ht β σ hβ)
  refine whp_pair (hup b true hb₁) (hup c false hc₁) ?_
  intro n _ G hg hm t hst
  rw [scale_unique hd' hst ht]
  intro β σ hβ
  cases σ
  · rw [hc₂ β hβ]
    exact hm
  · rw [hb₂ β hβ]
    exact hg

theorem profile41_of_fibers (h : CoarseFibers) : Profile41 :=
  coarse_mesh_transfer (coarse_mesh_of_parts coarse_upper_proved (coarse_lower_of_fibers h))

theorem short_layers_of_fibers (h : FineFibers) (ha : FineAnchors) : ShortLayers :=
  short_mesh_transfer (fine_mesh_of_parts fine_upper_proved (fine_lower_of_fibers h)) ha

theorem outcomes_of_fibers (hc : CoarseFibers) (hf : FineFibers) (ha : FineAnchors) :
    Profile41 ∧ ShortLayers ∧ Theorem51 ∧ Corollary53 ∧ BoundedStrips := by
  have h1 := profile41_of_fibers hc
  have h2 := short_layers_of_fibers hf ha
  exact ⟨h1,h2,turning_of_layers h2 h1⟩
end
end Transition.Relaxed
