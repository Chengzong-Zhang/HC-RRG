import Transition.GeometryVacancyFineMoment
import Transition.GeometryVacancyFieldTailWeighted

namespace Transition.Field.Fine
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy Band
open scoped Topology

/-- Saturation with the original tail-field mass premise, including equality
at the lower endpoint. No entry or nonhomogeneity premise is used. -/
def TailSaturation (d : ℕ) : Prop :=
  ∀ {V : Type} {N : V → Fin d → V} {v : V} {a : Forward N}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
    {c : ∀ k, RandomCover N v (G k) (σ k)} {l s τ : ℝ} {hl₀ : 0 ≤ l},
    GibbsBalls a ν l hl₀ → CoverLimit N v c ν id →
    0.999 ≤ l → l ≤ exp (5*log (L d)/L d) → Scale d s →
    (∀ k i, ((G k).neighborSet i).ncard = d) →
    (∀ᶠ k in atTop, SaturationEventWithSlack d (n k) (G k)) →
    power d (-β)/2 ≤ τ → τ ≤ power d (-β) →
    ∀ p : V → (V → Bool) → ℝ,
    (∀ w, TailPosterior N ν w (p w)) →
    (∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω,fun j => p (N w j) ω)) →
    let θ := l/(1+l)
    let t := (d:ℝ)*∫ ω, if 0.35 < p v ω then (1:ℝ) else 0 ∂ν
    let u := (d:ℝ)*∫ ω, if τ < p v ω ∧ p v ω ≤ 0.35 then (1:ℝ) else 0 ∂ν
    let D := (d:ℝ)*∫ ω, if 0.35 < p v ω then θ-p v ω else 0 ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂ν
    0.9999994*L d ≤ B →
    1.95*L d ≤ t ∧ t ≤ s+power d (-0.01) ∧
    u ≤ 1.1*max 0 (s-t)+power d (-0.01) ∧
    B ≤ θ*s-D-0.04*max 0 (s-t)+power d (-0.01)

theorem tail_saturation (wide : Wide d β)
    (hlarge : ∀ l : ℝ, 0 < l → l ≤ exp (5*log (L d)/L d) →
      l ≤ 1.05 ∧ l/(1+l) ≤ 0.5001) : TailSaturation d := by
  intro V N v a ν hν n G σ c l s τ hl₀ h hc hl₁ hl₂ hs hreg hgs hτ hτ' p hp ha θ t u D B hB
  let r := wide.toReady
  have hl : 0 < l := by linarith
  obtain ⟨hl',hθ'⟩ := hlarge l hl hl₂
  have hθ : 0.4995 ≤ θ := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hbox (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    filter_upwards [ha w] with ω he
    exact ⟨(he.equation hl).1.le,(he.equation hl).2.1.trans (hθ'.trans (by norm_num))⟩
  have hv : v ∈ Band.radius N 1 v := by simp [Band.radius]
  have hn (j : Fin d) : N v j ∈ Band.radius N 1 v :=
    Band.in_radius N 0 v j (by simp [Band.radius])
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites (Band.radius N 1 v) p hp hbox
  let R : ℕ → ℕ := fun k => 2*φ k+2
  let x : (V → Bool) → Star d := fun ω => (p v ω,fun j => p (N v j) ω)
  have hm (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hx : Measurable x := (hm v).prodMk (measurable_pi_lambda _ fun j => hm (N v j))
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)) := by
    filter_upwards [hφ] with ω hw
    exact (hw v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw (N v j) (hn j))
  obtain ⟨q,hq⟩ := reference_exists r.hd hl
  let ar := anchor wide hl hl' hq
  obtain ⟨ψ,hψ,hpair⟩ := pair_limit ar a.rev hc hlim (ha v)
  obtain ⟨hlaw,hlocal,_⟩ := law hpair ar (Eventually.of_forall fun k => hreg (ψ k))
    (fun k => msg_theta (G (ψ k)) hl₀ (σ (ψ k)) (R k))
  let f := fun k => fixed (G (ψ k)) l q (fieldMsg (G (ψ k)) (σ (ψ k)) l (R k))
  have hτ₀ : 0 < τ := (half_pos (rpow_pos_of_pos r.hp _)).trans_le hτ
  have ht := size_law_of_project (a:=0.35) (by norm_num) hlaw hx (ha v) hlocal
  have hH := size_law_of_project hτ₀ hlaw hx (ha v) hlocal
  have hw := weight_law_of_project (a:=0.35) (by norm_num) hlaw hx (ha v) hlocal
  have hmass := weight_law_of_project hτ₀ hlaw hx (ha v) hlocal
  let T := fun i => ((strong (fieldAt f i)).card:ℝ)/Transition.N (n (ψ i.2)) d
  let H := fun i => ((level τ (fieldAt f i)).card:ℝ)/Transition.N (n (ψ i.2)) d
  let Q := fun i => Field.B d (strong (fieldAt f i)) (fieldAt f i)
  let W := fun i => Field.B d (level τ (fieldAt f i)) (fieldAt f i)
  have ht' : Tendsto T stages (𝓝 t) := by
    simpa only [T,t,strong,level,limitTest,test,Bool.false_eq_true,if_false,mul_one] using ht
  have hH' : Tendsto H stages (𝓝 (d*limitTest x ν τ false)) := hH
  have hw' : Tendsto Q stages (𝓝 (d*limitTest x ν 0.35 true)) := hw
  have hmass' : Tendsto W stages (𝓝 B) := by
    have he (z : ℝ) : (if τ < z then (1:ℝ) else 0)*z = upper τ z := by
      by_cases hz : τ < z <;> simp [upper,hz]
    simpa only [W,B,limitTest,test,if_true,he,x] using hmass
  have hτlarge : τ ≤ 0.35 := hτ'.trans
    ((rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos] :
      -β ≤ -β/2)).trans (r.negligible.trans (by norm_num)))
  have hnorm : ∀ᶠ i in stages,
      1.95*L d ≤ T i ∧ T i ≤ s+power d (-0.01) ∧
        H i-T i ≤ 1.1*max 0 (s-T i)+power d (-0.01) ∧
        W i ≤ θ*s-(θ*T i-Q i)-0.04*max 0 (s-T i)+power d (-0.01) := by
    filter_upwards [stages_snd.eventually (hψ.eventually hgs),
      (shrink_limit.comp stages_fst).eventually (lt_mem_nhds zero_lt_one),
      hmass'.eventually (lt_mem_nhds
        (show 0.9999993*L d < B by linarith only [hB,r.hL]))] with i hgi hi hW
    let fi := fieldAt f i
    let Hi := level τ fi
    have he : Supersolution (G (ψ i.2)) l fi := down_data (hlocal i.2) hi (shrink_range i.1).2
    have hout (j) (hj : j ∉ Hi) : fi j ≤ power d (-β) :=
      (le_of_not_gt fun hh => hj (mem_filter.mpr ⟨mem_univ _,hh⟩)).trans hτ'
    have hin (j) (hj : j ∈ Hi) : power d (-β)/2 ≤ fi j := hτ.trans (mem_filter.mp hj).2.le
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hgi l fi he hθ hθ' Hi hin hout hW.le s hs
    refine ⟨h₁,h₂,?_,?_⟩
    · rw [card_sdiff (strong_subset r hout),
        Nat.cast_sub (card_le_card (strong_subset r hout)),sub_div] at h₃
      exact h₃
    · have heq : deficit d θ fi = θ*T i-Q i := by
        change _ = θ*((strong fi).card/Transition.N (n (ψ i.2)) d)-Field.B d (strong fi) fi
        rw [deficit,sum_sub_distrib,sum_const,nsmul_eq_mul,mass_eq]
        ring
      rw [heq] at h₄
      exact h₄
  have hUeq : (d:ℝ)*limitTest x ν τ false-t = u := by
    have hI (a : ℝ) : Integrable (fun ω => if a < p v ω then (1:ℝ) else 0) ν := by
      refine (integrable_const (μ:=ν) (1:ℝ)).mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (measurable_const.ite (measurableSet_lt measurable_const (hm v))
          measurable_const).aestronglyMeasurable
      · split <;> simp
    simp only [limitTest,x,test,Bool.false_eq_true,if_false,mul_one,t,u]
    rw [← mul_sub,← integral_sub (hI τ) (hI 0.35)]
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    by_cases h₁ : 0.35 < p v ω
    · simp [h₁,hτlarge.trans_lt h₁,not_le.mpr h₁]
    · simp [h₁,le_of_not_gt h₁]
  have hDeq : θ*t-(d:ℝ)*limitTest x ν 0.35 true = D := by
    let I : (V → Bool) → ℝ := fun ω => if 0.35 < p v ω then 1 else 0
    have hIm : Measurable I :=
      measurable_const.ite (measurableSet_lt measurable_const (hm v)) measurable_const
    have hIb (ω : V → Bool) : 0 ≤ I ω ∧ I ω ≤ 1 := by unfold I; split <;> norm_num
    have hi : Integrable I ν := (integrable_const (μ:=ν) (1:ℝ)).mono'
      hIm.aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [norm_eq_abs,abs_of_nonneg (hIb ω).1]
        exact (hIb ω).2)
    have hpI : Integrable (fun ω => I ω*p v ω) ν :=
      (integrable_const (μ:=ν) (1:ℝ)).mono' (hIm.mul (hm v)).aestronglyMeasurable (by
        filter_upwards [hbox v] with ω hw
        rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (hIb ω).1 hw.1)]
        exact mul_le_one₀ (hIb ω).2 hw.1 hw.2)
    change θ*((d:ℝ)*∫ ω, I ω ∂ν)-(d:ℝ)*(∫ ω, I ω*p v ω ∂ν) = D
    rw [mul_left_comm θ,← mul_sub,← integral_const_mul,← integral_sub (hi.const_mul θ) hpI]
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    by_cases hh : 0.35 < p v ω <;> simp [I,D,hh]
  letI := stages_nonempty
  have hz := (tendsto_const_nhds (x:=(0:ℝ))).max (ht'.const_sub s)
  have hU := (hH'.sub ht')
  rw [hUeq] at hU
  have hD := (ht'.const_mul θ).sub hw'
  rw [hDeq] at hD
  exact ⟨ge_of_tendsto ht' (hnorm.mono fun _ hi => hi.1),
    le_of_tendsto ht' (hnorm.mono fun _ hi => hi.2.1),
    le_of_tendsto_of_tendsto hU ((hz.const_mul _).add_const _) (hnorm.mono fun _ hi => hi.2.2.1),
    le_of_tendsto_of_tendsto hmass' (((hD.const_sub (θ*s)).sub
      (hz.const_mul _)).add_const _) (hnorm.mono fun _ hi => hi.2.2.2)⟩

def TailSaturationWhp : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (SaturationEventWithSlack d) ∧ TailSaturation d

theorem tail_saturation_whp_proved : TailSaturationWhp := by
  filter_upwards [saturated_with_slack_whp,wide_eventually (by norm_num [β] : 0 < β)
    (by norm_num [β]),activity_large] with d hs w hl
  exact ⟨hs,tail_saturation w hl⟩

end
end Transition.Field.Fine

#print axioms Transition.Field.Fine.tail_saturation_whp_proved



