import Transition.BarrierRayleigh
namespace Transition
noncomputable section
open Classical P8Hardcore Real Filter Set MeasureTheory
open scoped Topology

def timeAdjustment (d n : ℕ) := (2*Real.log n+2)/N n d

theorem adjustment_limit (d : ℕ) : Tendsto (timeAdjustment d) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht := ((hl.add hi).const_mul (2*(d:ℝ)))
  rw [add_zero,mul_zero] at ht
  refine ht.congr (fun n => ?_)
  unfold timeAdjustment N
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  ring

theorem initial_gap {n : ℕ} [Nonempty (Fin n)] (G : Graph n)
    (ha : 1/(2*(n:ℝ)^2) ≤ gap G 1) :
    logInverseBirthGap G 0 ≤ Real.log n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast ((Fin.pos_iff_nonempty (n := n)).mpr inferInstance)
  have hg : 0 < gap G 1 := (by positivity : 0 < 1/(2*(n:ℝ)^2)).trans_le ha
  rw [inverse_log_identity,clockScale,Fintype.card_fin,Real.exp_zero,
    ← Real.log_mul (by positivity) hg.ne',neg_le,← Real.log_inv,
    Real.log_le_log_iff (by positivity) (by positivity)]
  calc
    _ = (n:ℝ) * (1+1) * (1/(2*(n:ℝ)^2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem shifts_small {c : ℝ} (h : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ s B, Scale d s → Turn d s B →
    ∀ x ≤ Real.log 1.05, ∀ δ, δ = power d (-0.2405) ∨ δ = power d (-2*c) →
      0 < δ ∧ δ ≤ B ∧ x+δ ≤ 0.05 := by
  have ht := budget_limit h
  have hlog : Real.log 1.05 ≤ 0.0499 := by
    have hs := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05/1.025)
    rw [Real.log_div (by norm_num) (by norm_num)] at hs
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.025)]
  filter_upwards [large_degree,eventually_gt_atTop (1:ℕ),
    ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with d hd h1 hb s B hs hB x hx δ hδ
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hl := hd.2
  have hL : 0 < L d := by linarith
  have hm : δ ≤ majorant d c := by
    rcases hδ with rfl|rfl
    · exact majorant_bounds h1 c (by norm_num)
    · unfold majorant power
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1.le)
        (by linarith [min_le_right (0.0005:ℝ) (2*c)])
  have h0 : 0 < δ := by rcases hδ with rfl|rfl <;> unfold power <;> positivity
  obtain ⟨hlo,hhi,_⟩ := scale_sandwich hd.1 hl hs
  obtain ⟨t,ht,hb'⟩ := turn_bounds hl hlo hhi
  have heq := turn_unique hl hlo ht hB
  subst t
  have he : δ*L d ≤ 1 := by
    change 200000*((L d)^2*majorant d c) < 1 at hb
    have hh : L d ≤ (L d)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hh h0.le,mul_le_mul_of_nonneg_left hm (sq_nonneg (L d)),
      mul_pos h0 hL]
  have he' := (le_div_iff₀ hL).mpr he
  exact ⟨h0,he'.trans hb',by linarith [he'.trans ((div_le_iff₀ hL).mpr (by linarith) :
    1/L d ≤ 0.0001)]⟩

end
end Transition
