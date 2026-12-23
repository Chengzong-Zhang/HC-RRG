import Transition.GeometryVacancyFineEndpoint
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N' : V → Fin d → V} {v : V}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {p' : ∀ k, Fin (m k) → ℝ}
  {x : (V → Bool) → Band.Star d}
variable {a b : ℝ}

def Bounds (d : ℕ) (θ s z t u w b : ℝ) :=
  z*(L d-0.1) ≤ b ∧ 1.95*L d ≤ t ∧ t ≤ s+power d (-0.01) ∧
    u-t ≤ 1.1*max 0 (s-t)+power d (-0.01) ∧
    b ≤ θ*s-(θ*t-w)-0.04*max 0 (s-t)+power d (-0.01)

theorem finite_bounds (r : Ready d β) (e : Supersolution G l p) (hs : Scale d s)
    (hθ : 0.4995 ≤ l/(1+l)) (hu : l/(1+l) ≤ 0.5001)
    (hg : SaturationEvent d n G) (ha : power d (-β)/2 ≤ a) (ha' : a ≤ power d (-β))
    (hz : 0.9999999 ≤ b) (hm : b*(L d-0.1) ≤ B d (level a p) p) :
    Bounds d (l/(1+l)) s b ((strong p).card/N n d) ((level a p).card/N n d)
      (B d (strong p) p) (B d (level a p) p) := by
  have hout (i) (hi : i ∉ level a p) : p i ≤ power d (-β) :=
    (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)).trans ha'
  have hw := hg l p e hθ hu (level a p) (fun i hi => ha.trans (mem_filter.mp hi).2.le) hout
    ((show 0.9999994*L d ≤ 0.9999999*(L d-0.1) by linarith [r.logbig]).trans
      ((mul_le_mul_of_nonneg_right hz (by linarith [r.logbig])).trans hm)) s hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw
  refine ⟨hm,h₁,h₂,?_,?_⟩
  · rw [card_sdiff (strong_subset r hout),
      Nat.cast_sub (card_le_card (strong_subset r hout)),sub_div] at h₃
    exact h₃
  · have hh : deficit d (l/(1+l)) p = (l/(1+l))*((strong p).card/N n d)-B d (strong p) p := by
      rw [deficit,sum_sub_distrib,sum_const,nsmul_eq_mul,mass_eq]
      ring
    rw [hh] at h₄
    exact h₄

theorem bounds_limit {Z T U W B : ℕ × ℕ → ℝ} {t u w : ℝ}
    (hz : Tendsto Z stages (𝓝 1)) (ht : Tendsto T stages (𝓝 t)) (hu : Tendsto U stages (𝓝 u))
    (hw : Tendsto W stages (𝓝 w)) (hb : Tendsto B stages (𝓝 b))
    (he : ∀ᶠ i in stages, Bounds d θ s (Z i) (T i) (U i) (W i) (B i)) :
    Bounds d θ s 1 t u w b := by
  letI := stages_nonempty
  have hm := (tendsto_const_nhds (x:=(0:ℝ))).max (ht.const_sub s)
  exact ⟨le_of_tendsto_of_tendsto (hz.mul_const _) hb (he.mono fun _ h => h.1),
    ge_of_tendsto ht (he.mono fun _ h => h.2.1),le_of_tendsto ht (he.mono fun _ h => h.2.2.1),
    le_of_tendsto_of_tendsto (hu.sub ht) ((hm.const_mul _).add_const _)
      (he.mono fun _ h => h.2.2.2.1),
    le_of_tendsto_of_tendsto hb ((((ht.const_mul θ).sub hw).const_sub (θ*s)).sub
      (hm.const_mul _)|>.add_const _) (he.mono fun _ h => h.2.2.2.2)⟩

theorem strict (r : Ready d β) (r' : Ready d α) (hs : Scale d s)
    (h : Realization F l ν v x p')
    (hθ : 0.4995 ≤ l/(1+l)) (hu : l/(1+l) ≤ 0.5001)
    (hg : ∀ᶠ k in atTop, Entry d (m k) (F k) ∧ SaturationEvent d (m k) (F k))
    (ha : power d (-β)/2 ≤ a) (ha' : a ≤ power d (-β)) :
    Bounds d (l/(1+l)) s 1 (d*limitTest x ν 0.35 false) (d*limitTest x ν a false)
      (d*limitTest x ν 0.35 true) (d*limitTest x ν a true) := by
  have ha₀ := lt_of_lt_of_le (half_pos (rpow_pos_of_pos r.hp (-β))) ha
  have hz := shrink_limit.comp stages_fst
  have hm := h.vanish.const_mul (d:ℝ)
  rw [mul_zero] at hm
  refine bounds_limit hz (size_law (by norm_num) h) (size_law ha₀ h)
    (weight_law (by norm_num) h) (weight_law ha₀ h) ?_
  filter_upwards [hz.eventually (lt_mem_nhds (by norm_num : (0.9999999:ℝ)<1)),
      stages_snd.eventually h.high,stages_snd.eventually hg,stages_snd.eventually
      (hm.eventually (gt_mem_nhds zero_lt_one))] with u h₁ h₂ h₃ h₄
  have h₅ : (0.9999999:ℝ) ≤ shrink u.1 := h₁.le
  have h₆ : (d:ℝ)/m u.2*totalMismatch (F u.2) l (p' u.2) ≤ 1 := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact h₄.le
  exact finite_bounds r (down_data (h.localData u.2) (by linarith) (shrink_range u.1).2)
    hs hθ hu h₃.2 ha ha' h₅ (endpoint_mass r r' (h.localData u.2) h₂ hs h₃.1 h₆ h₅ ha')

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.strict


