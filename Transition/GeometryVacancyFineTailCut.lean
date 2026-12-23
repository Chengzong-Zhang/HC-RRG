import Transition.GeometryVacancyFieldTailWeighted
import Transition.GeometryVacancyFineNearUniform
import Transition.GeometryVacancyFieldTailTestBounds

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (σ k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

open Field.Fine in
/-- Arbitrary finite weights can be passed to the critical cut inequality using
their first moments, second moments and one joint edge moment. -/
theorem fine_weighted_cut_of_moment_limits
    (hcut : ∀ᶠ k in atTop, Cut.Estimate d (n k) (F k))
    {U W : ℝ} (hU : 0 ≤ U) (hU' : U ≤ 1) (hW : 0 ≤ W) (hW' : W ≤ 1)
    (u w : ∀ k, Fin (n k) → ℝ)
    (hu : ∀ k i, 0 ≤ u k i ∧ u k i ≤ U)
    (hw : ∀ k i, 0 ≤ w k i ∧ w k i ≤ W)
    {X Y Q₁ Q₂ P : ℝ}
    (hX : Tendsto (fun k => rateAvg (u k)) atTop (𝓝 X))
    (hY : Tendsto (fun k => rateAvg (w k)) atTop (𝓝 Y))
    (hQ₁ : Tendsto (fun k => rateAvg (fun i => (u k i)^2)) atTop (𝓝 Q₁))
    (hQ₂ : Tendsto (fun k => rateAvg (fun i => (w k i)^2)) atTop (𝓝 Q₂))
    (hpair : Tendsto (fun k => rateAvg (fun i => u k i*rateAdj (F k) (w k) i)) atTop (𝓝 P)) :
    |(d:ℝ)*P-((d:ℝ)*X)*((d:ℝ)*Y)| ≤
      5005*L d*(((d:ℝ)*X)*(√((d:ℝ)*Q₂)+W+power d (-1.5))+
        ((d:ℝ)*Y)*(√((d:ℝ)*Q₁)+U+power d (-1.5))) := by
  have he : ∀ᶠ k in atTop,
      |(d:ℝ)*rateAvg (fun i => u k i*rateAdj (F k) (w k) i) -
        ((d:ℝ)*rateAvg (u k))*((d:ℝ)*rateAvg (w k))| ≤
        5005*L d*(((d:ℝ)*rateAvg (u k))*(√((d:ℝ)*rateAvg (fun i => (w k i)^2))+W+power d (-1.5))+
          ((d:ℝ)*rateAvg (w k))*(√((d:ℝ)*rateAvg (fun i => (u k i)^2))+U+power d (-1.5))) := by
    filter_upwards [hcut] with k hk
    have hs (a : ℝ) : a/Transition.N (n k) d = (d:ℝ)*(a/(n k:ℝ)) := by
      unfold Transition.N
      rw [div_div_eq_mul_div]
      ring
    simpa only [hs, Cut.bilinear, Cut.vol, Cut.quad, rateAdj, rateAvg] using
      hk (u k) (w k) U W hU hU' hW hW' (hu k) (hw k)
  have hX' := hX.const_mul (d:ℝ)
  have hY' := hY.const_mul (d:ℝ)
  have hQ₁' := (hQ₁.const_mul (d:ℝ)).sqrt
  have hQ₂' := (hQ₂.const_mul (d:ℝ)).sqrt
  exact le_of_tendsto_of_tendsto (((hpair.const_mul (d:ℝ)).sub (hX'.mul hY')).abs)
    (((hX'.mul ((hQ₂'.add_const W).add_const (power d (-1.5)))).add
      (hY'.mul ((hQ₁'.add_const U).add_const (power d (-1.5))))).const_mul (5005*L d)) he

open Field.Fine in
/-- The second-moment form of the critical cut bound on the actual
adjacent stars, with the finite estimate's constant and both box bounds. -/
theorem CoverLimit.tail_fine_weighted_cut (hc : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    (hcᵥ : ∀ᶠ k in atTop, Cut.Estimate d (n k) (F k))
    {l M K : ℝ} (hM : 0 ≤ M) (hM' : M ≤ 1) (hK : 0 ≤ K) (hK' : K ≤ 1)
    (R : ℕ → ℕ) (x : V → (V → Bool) → Star d)
    (f g : Star d → ℝ) (hf : NeighborSymmetric f) (hg : NeighborSymmetric g)
    (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ M) (hgb : ∀ z, 0 ≤ g z ∧ g z ≤ K)
    (hlim : ∀ᵐ ω ∂ν,
      Tendsto (fun r => f (msgStar N v ω l (R r))) atTop (𝓝 (f (x v ω))) ∧
      Tendsto (fun r => g (msgStar N v ω l (R r))) atTop (𝓝 (g (x v ω))) ∧
      ∀ j, Tendsto (fun r => g (msgStar N (N v j) ω l (R r))) atTop (𝓝 (g (x (N v j) ω)))) :
    let X := (d:ℝ)*∫ ω, f (x v ω) ∂ν
    let Y := (d:ℝ)*∫ ω, g (x v ω) ∂ν
    let Q₁ := (d:ℝ)*∫ ω, f (x v ω)^2 ∂ν
    let Q₂ := (d:ℝ)*∫ ω, g (x v ω)^2 ∂ν
    |(d:ℝ)*(∫ ω, f (x v ω)*(∑ j, g (x (N v j) ω)) ∂ν)-X*Y| ≤
      5005*L d*(X*(√Q₂+K+power d (-1.5))+Y*(√Q₁+M+power d (-1.5))) := by
  intro X Y Q₁ Q₂
  obtain ⟨φ,u,w,hφ,hu,hw,hX,hY,hQ₁,hQ₂,hpair⟩ :=
    hc.tail_bilinear_diagonal rev hreg hM hK R x f g hf hg hfb hgb hlim
  exact fine_weighted_cut_of_moment_limits (hφ.eventually hcᵥ) hM hM' hK hK'
    u w hu hw hX hY hQ₁ hQ₂ hpair

open Field.Fine.Refined Vacancy in
/-- The small-neighbor expansion at the fine threshold is exact on the
aligned Gibbs star, with zero equation defect. -/
theorem Aligned.fine_tail_low {l τ : ℝ} {x : Star d}
    (h : Aligned l x) (q : Degree d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : τ ≤ power d (-0.245)) (hx : x.1 ≤ τ) :
    let R := ∏ j, (1-upper τ (x.2 j))
    let A := ∑ j, lower τ (x.2 j)
    0 < R ∧ 0 ≤ log (l*R/x.1)-A ∧
      log (l*R/x.1)-A ≤ 8*power d (-0.245)*(L d+A) := by
  have he := h.equation hl
  have hθ : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hb (j : Fin d) : 0 < x.2 j ∧ x.2 j ≤ 0.514 :=
    ⟨(he.2.2.1 j).1,(he.2.2.1 j).2.1.trans hθ⟩
  have h := refined_low q (univ : Finset (Fin d)) (A:=fun j => τ < x.2 j)
    hb (fun _ hj => (le_of_not_gt hj).trans hτ) he.1 (hx.trans hτ) hl hl'
  dsimp only at h
  rw [← he.2.2.2,sub_self,abs_zero,mul_zero,add_zero] at h
  simpa only [upper,lower,Field.high,Field.low] using h

open Field.Fine.Refined in
private theorem fine_centered_budget (q : Degree d) {X Y Q₁ Q₂ e : ℝ}
    (hX : 0 ≤ X ∧ X ≤ 10*L d^2) (hY : 0 ≤ Y ∧ Y ≤ 10*L d^2)
    (h₁ : Q₁ ≤ power d (-0.489)) (h₂ : Q₂ ≤ power d (-0.489))
    (he : |e| ≤ 5005*L d*(X*(√Q₂+power d (-0.245)+power d (-1.5))+
      Y*(√Q₁+power d (-0.245)+power d (-1.5)))) :
    |e| ≤ power d (-0.244) := by
  have ha (Q : ℝ) (hQ : Q ≤ power d (-0.489)) :
      √Q+power d (-0.245)+power d (-1.5) ≤ 3*power d (-0.2445) := by
    have ht : √Q ≤ power d (-0.2445) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨rpow_nonneg q.hp.le _,?_⟩
      rw [pow_two,q.prod,show (-0.2445:ℝ)+ -0.2445 = -0.489 by norm_num]
      exact hQ
    linarith only [ht,q.mono (by norm_num : (0.2445:ℝ) ≤ 0.245),
      q.mono (by norm_num : (0.2445:ℝ) ≤ 1.5)]
  have hz : 0 ≤ 3*power d (-0.2445) := by unfold power; positivity
  have hh (A Q : ℝ) (hA : 0 ≤ A ∧ A ≤ 10*L d^2) (hQ : Q ≤ power d (-0.489)) :
      A*(√Q+power d (-0.245)+power d (-1.5)) ≤ 10*L d^2*(3*power d (-0.2445)) :=
    (mul_le_mul_of_nonneg_left (ha Q hQ) hA.1).trans (mul_le_mul_of_nonneg_right hA.2 hz)
  have hL : 0 ≤ L d := zero_le_one.trans q.hl
  refine (he.trans (mul_le_mul_of_nonneg_left (add_le_add (hh X Q₂ hX h₂) (hh Y Q₁ hY h₁))
    (by positivity))).trans ?_
  convert q.absorb (by decide : 3 ≤ 22) (by norm_num : (300300:ℝ) ≤ 1000000000)
    (by norm_num : (0.0001:ℝ) ≤ 0.2445-0.244) using 1
  ring

/-- A test at the fine cutoff, with the same first and second moment
bounds used for each finite-field test in the paper. -/
def FineTailAdmissible (d : ℕ) (ν : Measure (V → Bool)) (f : (V → Bool) → ℝ) : Prop :=
  ((d:ℝ)*∫ ω, f ω ∂ν) ≤ 10*L d^2 ∧
  ((d:ℝ)*∫ ω, f ω^2 ∂ν) ≤ power d (-0.489)

def fineTailDefect (N : V → Fin d → V) (v : V) (p : V → (V → Bool) → ℝ)
    (l τ : ℝ) (ω : V → Bool) : ℝ :=
  if τ < p v ω then 0
  else log (l*(∏ j, (1-upper τ (p (N v j) ω)))/p v ω)-tailLowRow N v p τ ω

open Field.Fine.Refined in
/-- The clipped vacancy gives the affine lower bound used in the
fine hitting test, including high roots where both weights vanish. -/
theorem Aligned.fine_tail_affine_lower {l τ cap M : ℝ} {x : Star d}
    (h : Aligned l x) (q : Degree d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : τ ≤ power d (-0.245)) (hcap : 0 ≤ cap) :
    let A := ∑ j, lower τ (x.2 j)
    let U := ∏ j, (1-upper τ (x.2 j))
    let ξ := if τ < x.1 then 0 else log (l*U/x.1)-A
    l*exp (-M)*(exteriorStar τ cap x*(1-(A-M)-ξ)) ≤ lower τ x.1 := by
  intro A U ξ
  by_cases hhi : τ < x.1
  · simp [exteriorStar,lower,hhi]
  have hp := (h.equation hl).1
  have hlow := h.fine_tail_low q hl hl' hτ (le_of_not_gt hhi)
  have hU : 0 < U := hlow.1
  have hlog : 0 < l*U/x.1 := div_pos (mul_pos hl hU) hp
  have ha : 1-(A-M)-ξ ≤ exp (M-log (l*U/x.1)) := by
    refine le_trans (le_of_eq ?_) (add_one_le_exp _)
    simp only [ξ,hhi,if_false]
    ring
  have hV : exteriorStar τ cap x = min cap U := if_neg hhi
  rw [hV,lower,if_neg hhi]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (le_min hcap hU.le)) (mul_nonneg hl.le (exp_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_nonneg _))
    (mul_nonneg hl.le (exp_nonneg _))).trans_eq ?_
  have he : exp (-M)*exp (M-log (l*U/x.1)) = (l*U/x.1)⁻¹ := by
    rw [← exp_add,show -M+(M-log (l*U/x.1)) = -log (l*U/x.1) by ring,exp_neg,exp_log hlog]
  rw [show l*exp (-M)*(U*exp (M-log (l*U/x.1))) =
    (l*U)*(exp (-M)*exp (M-log (l*U/x.1))) by ring,he]
  field_simp

open Field.Fine.Refined in
/-- The cut estimate controls the actual equation error for every bounded
measurable test for which its mixed moment is available. -/
theorem fine_tail_test_of_cut {l τ : ℝ}
    (q : Degree d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω,fun j => p (N w j) ω))
    (hτ : τ ≤ power d (-0.245))
    (u : (V → Bool) → ℝ) (hmeasU : Measurable u)
    (hub : ∀ᵐ ω ∂ν, 0 ≤ u ω ∧ u ω ≤ power d (-0.245)) :
    let D := power d (-0.245)
    let m := fun ω => lower τ (p v ω)
    let M := (d:ℝ)*∫ ω, m ω ∂ν
    let A := tailLowRow N v p τ
    let ξ := fineTailDefect N v p l τ
    let U := (d:ℝ)*∫ ω, u ω ∂ν
    let Q₁ := (d:ℝ)*∫ ω, u ω^2 ∂ν
    let Q₂ := (d:ℝ)*∫ ω, m ω^2 ∂ν
    M ≤ 0.0002 → FineTailAdmissible d ν u → FineTailAdmissible d ν m →
    |(d:ℝ)*(∫ ω, u ω*A ω ∂ν)-U*M| ≤
      5005*L d*(U*(√Q₂+D+power d (-1.5))+M*(√Q₁+D+power d (-1.5))) →
    |(d:ℝ)*∫ ω, u ω*(A ω-M) ∂ν|+(d:ℝ)*∫ ω, u ω*ξ ω ∂ν ≤
      2*power d (-0.244) := by
  intro D m M A ξ U Q₁ Q₂ hM hU hLw hfin
  have hD : 0 ≤ D := rpow_nonneg q.hp.le _
  have hbox (w : V) : ∀ᵐ ω ∂ν, 0 ≤ lower τ (p w ω) ∧ lower τ (p w ω) ≤ D := by
    filter_upwards [ha w] with ω hw
    unfold lower
    split
    · exact ⟨le_rfl,hD⟩
    · exact ⟨(hw.equation hl).1.le,(le_of_not_gt ‹¬τ < p w ω›).trans hτ⟩
  have hμ (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hlowM (w : V) : Measurable (fun ω => lower τ (p w ω)) :=
    measurable_const.ite (measurableSet_lt measurable_const (hμ w)) (hμ w)
  have hmeasA : Measurable A := Finset.measurable_sum _ fun j _ => hlowM (N v j)
  have hmeasξ : Measurable ξ := by
    unfold ξ fineTailDefect
    apply measurable_const.ite (measurableSet_lt measurable_const (hμ v))
    apply Measurable.sub _ hmeasA
    apply Real.measurable_log.comp
    exact (measurable_const.mul (Finset.measurable_prod _ fun j _ =>
      measurable_const.sub ((hμ (N v j)).ite
        (measurableSet_lt measurable_const (hμ (N v j))) measurable_const))).div (hμ v)
  have hAbox : ∀ᵐ ω ∂ν, 0 ≤ A ω ∧ A ω ≤ (d:ℝ)*D := by
    filter_upwards [ae_all_iff.mpr fun j => hbox (N v j)] with ω hw
    refine ⟨sum_nonneg fun j _ => (hw j).1,?_⟩
    exact (sum_le_sum (g:=fun _ => D) (fun j _ => (hw j).2)).trans_eq (by simp)
  have hξbox : ∀ᵐ ω ∂ν, 0 ≤ ξ ω ∧ ξ ω ≤ 8*D*(L d+A ω) := by
    filter_upwards [ha v,hAbox] with ω hw hA
    by_cases hh : τ < p v ω
    · simp [ξ,fineTailDefect,hh,mul_nonneg,hD,(zero_le_one.trans q.hl).trans (le_add_of_nonneg_right hA.1)]
    · obtain ⟨_,hξ₁,hξ₂⟩ := hw.fine_tail_low q hl hl' hτ (le_of_not_gt hh)
      exact ⟨by simpa [ξ,fineTailDefect,hh,tailLowRow] using hξ₁,
        by simpa [ξ,fineTailDefect,hh,tailLowRow] using hξ₂⟩
  have hI (g : (V → Bool) → ℝ) (hg : Measurable g) (K : ℝ)
      (hb : ∀ᵐ ω ∂ν, 0 ≤ g ω ∧ g ω ≤ K) : Integrable g ν :=
    (integrable_const (μ:=ν) K).mono' hg.aestronglyMeasurable (hb.mono fun _ hw =>
      by simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2)
  have huI := hI u hmeasU D hub
  have huAI := hI (fun ω => u ω*A ω) (hmeasU.mul hmeasA) (D*((d:ℝ)*D))
    (by
      filter_upwards [hub,hAbox] with ω hu hw
      exact ⟨mul_nonneg hu.1 hw.1,mul_le_mul hu.2 hw.2 hw.1 hD⟩)
  have hL₀ : 0 ≤ L d := zero_le_one.trans q.hl
  have hξbound : ∀ᵐ ω ∂ν, 0 ≤ ξ ω ∧ ξ ω ≤ 8*D*(L d+(d:ℝ)*D) := by
    filter_upwards [hξbox,hAbox] with ω hw ha
    exact ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left ha.2 _) (by positivity))⟩
  have huξI := hI (fun ω => u ω*ξ ω) (hmeasU.mul hmeasξ) (D*(8*D*(L d+(d:ℝ)*D)))
    (by
      filter_upwards [hub,hξbound] with ω hu hw
      exact ⟨mul_nonneg hu.1 hw.1,mul_le_mul hu.2 hw.2 hw.1 hD⟩)
  have hnonU : 0 ≤ (d:ℝ)*∫ ω, u ω ∂ν :=
    mul_nonneg q.hp.le (integral_nonneg_of_ae (hub.mono fun _ hu => hu.1))
  have hnonM : 0 ≤ M :=
    mul_nonneg q.hp.le (integral_nonneg_of_ae ((hbox v).mono fun _ hw => hw.1))
  have he :
      (d:ℝ)*(∫ ω, u ω*(A ω-M) ∂ν) =
        (d:ℝ)*(∫ ω, u ω*A ω ∂ν) - ((d:ℝ)*∫ ω, u ω ∂ν)*M := by
    simp_rw [mul_sub]
    rw [integral_sub huAI (huI.mul_const M),integral_mul_const]
    ring
  have hcent : |(d:ℝ)*(∫ ω, u ω*(A ω-M) ∂ν)| ≤ power d (-0.244) := by
    rw [he]
    exact fine_centered_budget q ⟨hnonU,hU.1⟩ ⟨hnonM,hLw.1⟩ hU.2 hLw.2 hfin
  have hξcost := integral_mono_ae huξI
      (((huI.const_mul (L d)).add huAI).const_mul (8*D))
      (by
        filter_upwards [hξbox,hub] with ω hw hu
        have hle := mul_le_mul_of_nonneg_left hw.2 hu.1
        change u ω*ξ ω ≤ 8*D*(L d*u ω+u ω*A ω)
        convert hle using 1
        change _ = u ω*(8*D*(L d+A ω))
        ring)
  change (∫ ω, u ω*ξ ω ∂ν) ≤ ∫ ω, 8*D*(L d*u ω+u ω*A ω) ∂ν at hξcost
  rw [integral_const_mul,integral_add (huI.const_mul (L d)) huAI,integral_const_mul] at hξcost
  have hc' := mul_le_mul_of_nonneg_left hξcost q.hp.le
  have h₁ := ((abs_le.mp hcent).2.trans
    (rpow_le_one_of_one_le_of_nonpos q.one (by norm_num : (-0.244:ℝ) ≤ 0))) 
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hU.1 (add_nonneg hL₀ hnonM)
  have h₃ := mul_le_mul_of_nonneg_left (show L d+M ≤ 2*L d by linarith [q.hl])
    (show 0 ≤ 10*L d^2 by positivity)
  have hh := mul_le_mul_of_nonneg_left (show (d:ℝ)*(L d*(∫ ω, u ω ∂ν)+(∫ ω, u ω*A ω ∂ν)) ≤
        1+10*L d^2*(2*L d) by nlinarith only [h₁,h₂,h₃]) (show 0 ≤ 8*D by positivity)
  have hbudget := q.absorb (by decide : 3 ≤ 22) (by norm_num : (200:ℝ) ≤ 1000000000)
    (by norm_num : (0.0001:ℝ) ≤ 0.245-0.244)
  have hL₁ := mul_le_mul_of_nonneg_right (one_le_pow₀ q.hl (n:=3)) hD
  have hξ' : (d:ℝ)*∫ ω, u ω*ξ ω ∂ν ≤ power d (-0.244) := by
    change 200*L d^3*D ≤ _ at hbudget
    calc
      _ ≤ (d:ℝ)*(8*D*(L d*(∫ ω, u ω ∂ν)+(∫ ω, u ω*A ω ∂ν))) := hc'
      _ = 8*D*((d:ℝ)*(L d*(∫ ω, u ω ∂ν)+(∫ ω, u ω*A ω ∂ν))) := by ring
      _ ≤ _ := hh.trans (calc
        _ = 8*D+160*L d^3*D := by ring
        _ ≤ 200*L d^3*D := by linarith only [hL₁,mul_nonneg (pow_nonneg hL₀ 3) hD]
        _ ≤ _ := hbudget)
  linarith only [hcent,hξ']

open Field.Fine Field.Fine.Refined in
/-- Centering and the Gibbs-equation error are controlled for the
same admissible test on the actual fine tail field. -/
theorem GibbsBalls.tail_fine_test {a : Forward N} {l τ : ℝ} {h₀ : 0 ≤ l}
    (h : GibbsBalls a ν l h₀) (hc : CoverLimit N v c ν id)
    (q : Degree d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    (hcut : ∀ᶠ k in atTop, Cut.Estimate d (n k) (F k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω))
    (hτ : τ ≤ power d (-0.245))
    (hno : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ)
    (f : Star d → ℝ) (hf : NeighborSymmetric f) (hfmeas : Measurable f)
    (hfbox : ∀ z, 0 ≤ f z ∧ f z ≤ power d (-0.245))
    (hcont : ∀ᵐ ω ∂ν, ContinuousAt f (p v ω, fun j => p (N v j) ω)) :
    let m := fun ω => lower τ (p v ω)
    let M := (d:ℝ)*∫ ω, m ω ∂ν
    let A := tailLowRow N v p τ
    let ξ := fineTailDefect N v p l τ
    let u := fun ω => f (p v ω, fun j => p (N v j) ω)
    M ≤ 0.0002 → FineTailAdmissible d ν u → FineTailAdmissible d ν m →
    |(d:ℝ)*∫ ω, u ω*(A ω-M) ∂ν| + (d:ℝ)*∫ ω, u ω*ξ ω ∂ν ≤
      2*power d (-0.244) := by
  intro m M A ξ u hM hU hLw
  let D := power d (-0.245)
  let x (w : V) (ω : V → Bool) : Star d := (p w ω,fun j => p (N w j) ω)
  let g : Star d → ℝ := fun z => min D (max 0 (lower τ z.1))
  have hD : 0 ≤ D := rpow_nonneg q.hp.le _
  have hD' : D ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
  have hb (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ⟩
  have hbox (w : V) : ∀ᵐ ω ∂ν, 0 ≤ lower τ (p w ω) ∧ lower τ (p w ω) ≤ D := by
    filter_upwards [hb w] with ω hw
    unfold lower
    split
    · exact ⟨le_rfl,hD⟩
    · exact ⟨hw.1,(le_of_not_gt ‹¬τ < p w ω›).trans hτ⟩
  have hgbox (z : Star d) : 0 ≤ g z ∧ g z ≤ D :=
    ⟨le_min hD (le_max_left _ _),min_le_left _ _⟩
  have hgv (w : V) : (fun ω => g (x w ω)) =ᵐ[ν] fun ω => lower τ (p w ω) := by
    filter_upwards [hbox w] with ω hw
    simp [g,x,max_eq_right hw.1,min_eq_right hw.2]
  have hv : v ∈ radius N 2 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 2 v := in_radius N 1 v j (by simp [radius])
  have hv₁ : v ∈ radius N 1 v := by simp [radius]
  have hn₁ (j : Fin d) : N v j ∈ radius N 1 v := in_radius N 0 v j (by simp [radius])
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites (radius N 2 v) p hp hb
  let R := fun k => 2*φ k+2
  have hcutlim : ∀ᵐ ω ∂ν,
      Tendsto (fun r => f (msgStar N v ω l (R r))) atTop (𝓝 (f (x v ω))) ∧
      Tendsto (fun r => g (msgStar N v ω l (R r))) atTop (𝓝 (g (x v ω))) ∧
      ∀ j, Tendsto (fun r => g (msgStar N (N v j) ω l (R r))) atTop (𝓝 (g (x (N v j) ω))) := by
    filter_upwards [hφ,hcont,hno v hv₁,ae_all_iff.mpr fun j => hno _ (hn₁ j)]
      with ω hw hf₀ hnv hnj
    have hg₀ (w : V) (hw' : w ∈ radius N 2 v) (hno' : p w ω ≠ τ) :
        Tendsto (fun r => g (msgStar N w ω l (R r))) atTop (𝓝 (g (x w ω))) := by
      have hh := hw w hw'
      have hlow : Tendsto (fun r => lower τ (rootMsg N ω l (R r) w)) atTop
          (𝓝 (lower τ (p w ω))) := by
        by_cases he : τ < p w ω
        · rw [lower,if_pos he]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hh.eventually (lt_mem_nhds he)] with k hk
          exact (if_pos (show τ < rootMsg N ω l (R k) w from hk)).symm
        · rw [lower,if_neg he]
          refine hh.congr' ?_
          have hlt : p w ω < τ := lt_of_le_of_ne (le_of_not_gt he) hno'
          filter_upwards [hh.eventually (gt_mem_nhds hlt)] with k hk
          exact (if_neg (not_lt_of_ge (show rootMsg N ω l (R k) w < τ from hk).le)).symm
      have hc' : Continuous (fun z : ℝ => min D (max 0 z)) :=
        continuous_const.min (continuous_const.max continuous_id)
      exact (hc'.tendsto _).comp hlow
    exact ⟨hf₀.tendsto.comp ((hw v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw _ (hn j))),
      hg₀ v hv hnv,fun j => hg₀ _ (hn j) (hnj j)⟩
  have hfin := hc.tail_fine_weighted_cut a.rev hreg hcut hD hD' hD hD' R x f g hf
    (fun _ _ => rfl) hfbox hgbox hcutlim
  dsimp only at hfin
  rw [integral_congr_ae (hgv v),integral_congr_ae ((hgv v).mono fun _ hw => congrArg (·^2) hw)] at hfin
  have hAeq : (fun ω => f (x v ω)*(∑ j, g (x (N v j) ω))) =ᵐ[ν] fun ω => u ω*A ω := by
    filter_upwards [ae_all_iff.mpr fun j => hgv (N v j)] with ω hw
    exact congrArg (fun y => f (x v ω)*y) (sum_congr rfl fun j _ => hw j)
  rw [integral_congr_ae hAeq] at hfin
  exact fine_tail_test_of_cut (v:=v) q hl hl' p hp ha hτ u
    (hfmeas.comp ((((hp v).1 0).mono (outside_sub _) le_rfl).prodMk
      (measurable_pi_lambda _ fun j => (((hp (N v j)).1 0).mono (outside_sub _) le_rfl))))
    (Eventually.of_forall fun ω => hfbox (x v ω)) hM hU hLw hfin

open Field.Fine in
/-- Joint finite approximation of a test and the low field. Besides the
marginal moments, the mixed edge moment is part of the convergence. -/
def FineTailFiniteTest {G : ∀ k, Graph (n k)} (p : V → (V → Bool) → ℝ)
    (τ : ℝ) (u : (V → Bool) → ℝ) (v : V) (ν : Measure (V → Bool)) : Prop :=
  let D := power d (-0.245)
  ∃ t m : ∀ k, Fin (n k) → ℝ,
    (∀ k i, 0 ≤ t k i ∧ t k i ≤ D) ∧ (∀ k i, 0 ≤ m k i ∧ m k i ≤ D) ∧
    Tendsto (fun k => rateAvg (t k)) atTop (𝓝 (∫ ω, u ω ∂ν)) ∧
    Tendsto (fun k => rateAvg (m k)) atTop (𝓝 (∫ ω, lower τ (p v ω) ∂ν)) ∧
    Tendsto (fun k => rateAvg (fun i => (t k i)^2)) atTop (𝓝 (∫ ω, u ω^2 ∂ν)) ∧
    Tendsto (fun k => rateAvg (fun i => (m k i)^2)) atTop
      (𝓝 (∫ ω, (lower τ (p v ω))^2 ∂ν)) ∧
    Tendsto (fun k => rateAvg (fun i => t k i*rateAdj (G k) (m k) i)) atTop
      (𝓝 (∫ ω, u ω*tailLowRow N v p τ ω ∂ν))

open Field.Fine Field.Fine.Refined in
/-- The fine-cutoff test bound for arbitrary jointly approximated marks. -/
def FineTailMarkedTest : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
    {n : ℕ → ℕ} {G : ∀ k, Graph (n k)}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν] {l τ : ℝ},
    Degree d → 0 < l → l ≤ 1.05 → τ ≤ power d (-0.245) →
    (∀ᶠ k in atTop, Cut.Estimate d (n k) (G k)) →
    ∀ p : V → (V → Bool) → ℝ,
    (∀ w, TailPosterior N ν w (p w)) →
    (∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω)) →
    ∀ u : (V → Bool) → ℝ, Measurable u →
    (∀ᵐ ω ∂ν, 0 ≤ u ω ∧ u ω ≤ power d (-0.245)) →
    FineTailFiniteTest (N:=N) (G:=G) p τ u v ν →
    let m := fun ω => lower τ (p v ω)
    let M := (d:ℝ)*∫ ω, m ω ∂ν
    let A := tailLowRow N v p τ
    let ξ := fineTailDefect N v p l τ
    M ≤ 0.0002 → FineTailAdmissible d ν u → FineTailAdmissible d ν m →
    |(d:ℝ)*∫ ω, u ω*(A ω-M) ∂ν|+(d:ℝ)*∫ ω, u ω*ξ ω ∂ν ≤
      2*power d (-0.244)

theorem fine_tail_marked_test_proved : FineTailMarkedTest := by
  intro V d N v n G ν hν l τ q hl hl' hτ hcut p hp ha u hmu hub hlim m M A ξ hM hU hm
  obtain ⟨u₀,m₀,hu₀,hm₀,hX,hY,hQ₁,hQ₂,hpair⟩ := hlim
  have hD : 0 ≤ power d (-0.245) := rpow_nonneg q.hp.le _
  have hD' : power d (-0.245) ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
  exact fine_tail_test_of_cut (v:=v) q hl hl' p hp ha hτ u hmu hub hM hU hm
    (fine_weighted_cut_of_moment_limits hcut hD hD' hD hD' u₀ m₀ hu₀ hm₀
      hX hY hQ₁ hQ₂ hpair)
end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_fine_weighted_cut
#print axioms Transition.Band.Aligned.fine_tail_low
#print axioms Transition.Band.Aligned.fine_tail_affine_lower
#print axioms Transition.Band.GibbsBalls.tail_fine_test
#print axioms Transition.Band.fine_tail_marked_test_proved

