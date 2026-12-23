import Transition.GeometryVacancyFieldTailMass
import Transition.GeometryVacancyFieldEarlyBudget
import Transition.GeometryVacancyFieldEarlyChoice

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

private theorem early_finite_hit {d n : ℕ} {G : Graph n} {H Y : Finset (Fin n)}
    {p : Fin n → ℝ} {a γ K : ℝ}
    (hd : 0 < d) (hn : 0 < n) (ha : 0 ≤ a) (hK : 0 ≤ K) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 0.514)
    (hY : Y ⊆ H) (hy : (Y.card:ℝ) ≤ y d β*N n d)
    (hh : γ*total G H (Field.high (· ∈ H) p) 1 ≤ tested G H Y (Field.high (· ∈ H) p) 1) :
    let w := Field.high (· ∈ H) p
    let m := Field.low (· ∈ H) p
    let R := raw G H w
    (d:ℝ)*rateAvg (fun i => γ*a*R i)- (d:ℝ)*rateAvg (fun i => |a*R i-m i|) ≤
      y d β*K + (d:ℝ)*rateAvg (fun i => if i ∈ H then max 0 (Field.row G m i-K) else 0) := by
  intro w m R
  have hρ : 0 ≤ (d:ℝ)/n := by positivity
  have hw (i : Fin n) : 0 ≤ w i ∧ w i ≤ 0.514 := by
    unfold w Field.high
    split
    · exact hp i
    · norm_num
  rw [← raw_total G H w hw,← raw_tested G H Y w hw] at hh
  have h₁ : γ*a*(∑ i, R i) ≤ ∑ i, if 0 < degreeInto G Y i then a*R i else 0 := by
    have ht := mul_le_mul_of_nonneg_right hh ha
    have hr : ∑ i, (if 0 < degreeInto G Y i then raw G H w i else 0)*a =
        ∑ i, if 0 < degreeInto G Y i then a*R i else 0 := by
      apply sum_congr rfl
      intro i _
      split <;> simp [R,mul_comm]
    rw [sum_mul,hr] at ht
    exact (show γ*a*(∑ i, R i) = γ*(∑ i, raw G H w i)*a by unfold R; ring).le.trans ht
  have h₂ : (∑ i, if 0 < degreeInto G Y i then a*R i else 0) -
      (∑ i, |a*R i-m i|) ≤ Field.hitMass G Y m := by
    rw [Field.hitMass,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    split
    next hi => linarith only [le_abs_self (a*R i-m i)]
    next hi => linarith only [abs_nonneg (a*R i-m i)]
  have h₃ := Field.hit_mass_bound G Y (m:=m) (fun i => by
    unfold m Field.low
    split
    · exact le_rfl
    · exact (hp i).1)
  have h₄ : (∑ j ∈ Y, Field.row G m j) ≤
      K*(Y.card:ℝ)+(∑ i, if i ∈ H then max 0 (Field.row G m i-K) else 0) := by
    have hu : ∀ i ∈ Y, Field.row G m i ≤ K+(if i ∈ H then max 0 (Field.row G m i-K) else 0) := by
      intro i hi
      rw [if_pos (hY hi)]
      linarith only [le_max_right (0:ℝ) (Field.row G m i-K)]
    have hs := sum_le_sum (s:=Y) hu
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm] at hs
    exact hs.trans (add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      split
      · exact le_max_left _ _
      · exact le_rfl) _)
  have h₅ : (d:ℝ)/n*(K*(Y.card:ℝ)) ≤ y d β*K := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hK) hρ).trans_eq ?_
    unfold N
    field_simp [Nat.cast_ne_zero.mpr hn.ne',Nat.cast_ne_zero.mpr hd.ne']
    ring
  unfold rateAvg
  rw [← mul_sum]
  have hsum := mul_le_mul_of_nonneg_left ((sub_le_sub_right h₁ _).trans (h₂.trans (h₃.trans h₄))) hρ
  rw [mul_add] at hsum
  have hsum' := hsum.trans (add_le_add_right h₅ _)
  convert hsum' using 1 <;> ring

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}
  {τ β : ℝ} {x : Ω → Star d}

private theorem early_row_limit (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (f : Row → ℝ) (hf : Continuous f) :
    Tendsto (fun k => (d:ℝ)*rateAvg (f ∘ graphRow (G k) τ (p k))) atTop
      (𝓝 ((d:ℝ)*∫ ω, f (treeRow τ (x ω)) ∂ν)) := by
  have h₀ := h f hf
  rw [integral_map (f:=fun y => f (treeRow τ y)) hx.aemeasurable
    (hf.measurable.comp (treeRow_measurable τ)).aestronglyMeasurable] at h₀
  exact h₀.const_mul _

/-- From the finite hitting bound and the actual exterior L¹ estimate,
the early range has at most 2y high sites in the limiting normalization. -/
theorem tail_early_count_of_approx (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (w : Field.Wide d β) (hτ : 0 < τ)
    (hpos : ∀ᶠ k in atTop, 0 < n k) (hp : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 0.514)
    (hcut : ∀ᶠ k in atTop, CriticalCut 1000 (1/2) d (G k))
    (hclaim : ∀ᶠ k in atTop, Claim d β (n k) (G k)) :
    let S := (d:ℝ)*∫ ω, (if τ < (x ω).1 then (1:ℝ) else 0) ∂ν
    let B := (d:ℝ)*∫ ω, (treeRow τ (x ω)).1 ∂ν
    let M := (d:ℝ)*∫ ω, (treeRow τ (x ω)).2.1 ∂ν
    let R := (d:ℝ)*∫ ω, (treeRow τ (x ω)).2.2.2.2 ∂ν
    S < 5*L d*power d β → B < 0.985*L d → 0.005*L d ≤ M → 0 < R →
    (∀ᵐ ω ∂ν, τ < (x ω).1 → (treeRow τ (x ω)).2.2.2.1 ≤ β*L d+log 2.1) →
    (d:ℝ)*∫ ω, |(M/R)*(treeRow τ (x ω)).2.2.2.2-(treeRow τ (x ω)).2.1| ∂ν ≤
      power d (-β/5) →
    S ≤ 2*y d β := by
  intro S B M R hS hB hM hR hrow hL1
  apply le_of_not_gt
  intro hfail
  let r := w.toReady
  let A : Row → ℝ := fun z => min 1 (z.1/τ)
  let a := M/R
  let γ := 0.25*y d β
  let K := β*L d+log 2.1
  let H (k : ℕ) := univ.filter fun i => τ < p k i
  let f : Row → ℝ := fun z => γ*a*z.2.2.2.2
  let g : Row → ℝ := fun z => |a*z.2.2.2.2-z.2.1|
  let e : Row → ℝ := fun z => A z * max 0 (z.2.2.2.1-K)
  have hL : 0 < L d := by linarith [r.hL]
  have ha : 0 ≤ a := div_nonneg (by linarith only [hM,hL]) hR.le
  have hK : 0 ≤ K := add_nonneg (mul_nonneg r.pos.le hL.le) (log_nonneg (by norm_num))
  have hf : Continuous f := continuous_const.mul continuous_snd.snd.snd.snd
  have hg : Continuous g := ((continuous_const.mul continuous_snd.snd.snd.snd).sub
    continuous_snd.fst).abs
  have hA : Continuous A := continuous_const.min (continuous_fst.div_const τ)
  have he : Continuous e := hA.mul (continuous_const.max
    (continuous_snd.snd.snd.fst.sub continuous_const))
  have hA_eq (z : ℝ) : min 1 (upper τ z/τ) = if τ < z then 1 else 0 := by
    by_cases hz : τ < z
    · have h₀ : 1 ≤ z/τ := (le_div_iff₀ hτ).mpr (by simpa using hz.le)
      simp [upper,hz,min_eq_left h₀]
    · simp [upper,hz]
  have hcLim : Tendsto (fun k => (d:ℝ)*(((H k).card:ℝ)/n k)) atTop (𝓝 S) := by
    have heq (ω : Ω) : A (treeRow τ (x ω)) = if τ < (x ω).1 then 1 else 0 :=
      hA_eq _
    have hh := early_row_limit h hx A hA
    simp_rw [heq] at hh
    apply hh.congr
    intro k
    unfold rateAvg
    congr 2
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    change A (graphRow (G k) τ (p k) i) = _
    simp [A,graphRow,hA_eq,H]
  have hbLim : Tendsto (fun k => Vacancy.mass d (upper τ ∘ p k)) atTop (𝓝 B) := by
    apply (early_row_limit h hx Prod.fst continuous_fst).congr
    intro k
    change (d:ℝ)*rateAvg (upper τ ∘ p k) = _
    unfold rateAvg Vacancy.mass
    ring
  have hfLim : Tendsto (fun k => (d:ℝ)*rateAvg (f ∘ graphRow (G k) τ (p k))) atTop
      (𝓝 (γ*M)) := by
    have hh := early_row_limit h hx f hf
    have hR' : (d:ℝ)*(∫ ω, f (treeRow τ (x ω)) ∂ν) = γ*M := by
      unfold f
      rw [integral_const_mul]
      calc
        _ = γ*((M/R)*R) := by unfold a R; ring
        _ = _ := by rw [div_mul_cancel₀ _ hR.ne']
    rwa [hR'] at hh
  have heLim : Tendsto (fun k => (d:ℝ)*rateAvg (e ∘ graphRow (G k) τ (p k))) atTop (𝓝 0) := by
    have hh := early_row_limit h hx e he
    have heq : (fun ω => e (treeRow τ (x ω))) =ᵐ[ν] fun _ => 0 := by
      filter_upwards [hrow] with ω hw
      change min 1 (upper τ (x ω).1/τ)*max 0 ((treeRow τ (x ω)).2.2.2.1-K) = 0
      rw [hA_eq]
      by_cases hh : τ < (x ω).1
      · have hh' : (treeRow τ (x ω)).2.2.2.1 ≤ K := hw hh
        simp only [if_pos hh,max_eq_left (sub_nonpos.mpr hh'),mul_zero]
      · simp [hh]
    rw [integral_congr_ae heq,integral_zero,mul_zero] at hh
    exact hh
  have hfine : ∀ᶠ k in atTop, (d:ℝ)*rateAvg (f ∘ graphRow (G k) τ (p k))-
      (d:ℝ)*rateAvg (g ∘ graphRow (G k) τ (p k)) ≤
      y d β*K+(d:ℝ)*rateAvg (e ∘ graphRow (G k) τ (p k)) := by
    have hB' : B < 0.986*L d := by linarith
    filter_upwards [hpos,hcut,hclaim,hcLim.eventually (gt_mem_nhds hS),
      hcLim.eventually (lt_mem_nhds hfail),hbLim.eventually (gt_mem_nhds hB')] with
      k hnk hck hvk hsk hfk hbk
    have hn' : 0 < (n k:ℝ) := Nat.cast_pos.mpr hnk
    have hpop (C : ℝ) : (d:ℝ)*(((H k).card:ℝ)/n k) ≤ C ↔ ((H k).card:ℝ) ≤ C*N (n k) d := by
      rw [← mul_div_assoc,div_le_iff₀ hn',mul_comm (d:ℝ),← le_div_iff₀ r.hp,N,mul_div_assoc]
    have hsk' : ((H k).card:ℝ) ≤ 5*N (n k) d*L d*power d β := by
      convert (hpop _).mp hsk.le using 1
      ring
    have hfk' : 2*(y d β*N (n k) d) < ((H k).card:ℝ) := by
      apply lt_of_not_ge
      intro hh
      have hh' : ((H k).card:ℝ) ≤ (2*y d β)*N (n k) d := by simpa [mul_assoc] using hh
      exact (not_lt_of_ge ((hpop _).mpr hh')) hfk
    let W := Field.high (· ∈ H k) (p k)
    let U := Field.low (· ∈ H k) (p k)
    have hW : W = upper τ ∘ p k := by ext i; simp [W,H,Field.high,upper]
    have hU : U = lower τ ∘ p k := by ext i; simp [U,H,Field.low,lower]
    have hW' (i : Fin (n k)) : 0 ≤ W i ∧ W i ≤ 0.514 := by
      unfold W Field.high
      split
      · exact hp k i
      · norm_num
    have hW₀ (i : Fin (n k)) (hi : i ∉ H k) : W i = 0 := if_neg hi
    obtain ⟨Y,hY,hy,hdeg⟩ := Field.early_selection w hnk hck hsk' hfk'
    have htest := ((hvk (H k) W hW' hW₀).1 hsk' (by rw [hW]; exact hbk.le)).2
      Y ⟨hY,hy,hdeg⟩
    have hy' : (Y.card:ℝ) ≤ y d β*N (n k) d := by
      rw [hy]
      exact Nat.floor_le (mul_nonneg (rpow_nonneg r.hp.le _) (by unfold N; positivity))
    have hh := early_finite_hit r.hd hnk ha hK (hp k) hY hy' htest
    have hrow' (i : Fin (n k)) :
        (graphRow (G k) τ (p k) i).2.2.2.1 = Field.row (G k) U i := by
      change rateAdj (G k) (lower τ ∘ p k) i = _
      rw [← hU]
      simp only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,Field.row,Field.neighbors]
    have heq (i : Fin (n k)) : e (graphRow (G k) τ (p k) i) =
        if i ∈ H k then max 0 (Field.row (G k) U i-K) else 0 := by
      unfold e
      rw [hrow']
      change min 1 (upper τ (p k i)/τ)*_ = _
      simp only [hA_eq]
      by_cases hi : τ < p k i <;> simp [H,hi]
    rw [show e ∘ graphRow (G k) τ (p k) = _ from funext heq]
    change (d:ℝ)*rateAvg (fun i => γ*a*raw (G k) (H k) (upper τ ∘ p k) i)-
      (d:ℝ)*rateAvg (fun i => |a*raw (G k) (H k) (upper τ ∘ p k) i-(lower τ ∘ p k) i|) ≤ _
    rw [← hW,← hU]
    exact hh
  have hall := le_of_tendsto_of_tendsto (hfLim.sub (early_row_limit h hx g hg))
    (heLim.const_add (y d β*K)) hfine
  rw [add_zero] at hall
  exact (not_le_of_gt (Field.early_budget w hM)) ((sub_le_sub_left hL1 _).trans hall)

/-- The row bound on every high root of the exact Gibbs field in the
early range. -/
theorem Aligned.tail_early_row {z : Star d} {l : ℝ} (e : Aligned l z)
    (r : Ready d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : power d (-β)/2 ≤ τ) (hz : τ < z.1) :
    (treeRow τ z).2.2.2.1 ≤ β*L d+log 2.1 := by
  obtain ⟨hp,hp',hn,he⟩ := e.equation hl
  have hθ : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs : 0 < 1-z.1 := sub_pos.mpr (hp'.trans_lt hθ)
  have hD : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hrow : (treeRow τ z).2.2.2.1 ≤ Field.z l z.1 := by
    rw [he]
    change (∑ j, lower τ (z.2 j)) ≤ _
    apply sum_le_sum
    intro j _
    have hb := Field.phi_lower hp.le (hn j).1.le (hn j).2.2
    change lower τ (z.2 j) ≤ _
    unfold lower
    split
    · exact (hn j).1.le.trans hb
    · exact hb
  have hrat : l*(1-z.1)/z.1 ≤ 2.1/power d (-β) := by
    have h₀ : l*(1-z.1) ≤ 1.05 :=
      (mul_le_of_le_one_right hl.le (by linarith)).trans hl'
    rw [div_le_div_iff₀ hp hD]
    linarith only [mul_le_mul_of_nonneg_right h₀ hD.le, (hτ.trans hz.le)]
  refine hrow.trans ((log_le_log (by positivity) hrat).trans_eq ?_)
  rw [log_div (by norm_num) hD.ne',power,log_rpow r.hp,L]
  ring

variable {V : Type} {N' : V → Fin d → V} {v : V}
  {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]

/-- Early-range high-site count on the designated tail field, using the
already verified Jensen and L¹ conclusions. -/
theorem tail_early_count {l : ℝ} (u : V → (V → Bool) → ℝ)
    (w : Field.Wide d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : power d (-β)/2 ≤ τ)
    (hp : ∀ z, TailPosterior N' μ z (u z))
    (hal : ∀ᵐ ω ∂μ, Aligned l (u v ω, fun j => u (N' v j) ω))
    (h : Approx G p τ (μ.map (fun ω => (u v ω, fun j => u (N' v j) ω))))
    (hpos : ∀ᶠ k in atTop, 0 < n k) (hfield : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 0.514)
    (hcut : ∀ᶠ k in atTop, CriticalCut 1000 (1/2) d (G k))
    (hclaim : ∀ᶠ k in atTop, Claim d β (n k) (G k)) :
    let S := (d:ℝ)*∫ ω, (if τ < u v ω then (1:ℝ) else 0) ∂μ
    let B := (d:ℝ)*∫ ω, upper τ (u v ω) ∂μ
    let M := (d:ℝ)*∫ ω, lower τ (u v ω) ∂μ
    let R := (d:ℝ)*∫ ω, lowExteriorWeight N' v u τ 1 ω ∂μ
    S < 5*L d*power d β → B < 0.985*L d → 0 < M → M ≤ 2*L d →
    power d 0.01 ≤ R →
    log (l*R/M) ≤ M+Field.radius d β →
    (d:ℝ)*∫ ω, |M*(lowExteriorWeight N' v u τ 1 ω/R)-lower τ (u v ω)| ∂μ ≤
      power d (-β/5) →
    S ≤ 2*y d β := by
  intro S B M R hS hB hM hM' hR hJ hL1
  have r := w.toReady
  by_cases hact : l ≤ power d (-β)/2
  · have he : (fun ω => if τ < u v ω then (1:ℝ) else 0) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hal] with ω hw
      have he : u v ω ≤ l := (hw.equation hl).2.1.trans
        (div_le_self hl.le (by linarith))
      simp [not_lt.mpr (he.trans (hact.trans hτ))]
    change (d:ℝ)*(∫ ω, (if τ < u v ω then (1:ℝ) else 0) ∂μ) ≤ _
    rw [integral_congr_ae he,integral_zero,mul_zero]
    exact mul_nonneg (by norm_num) (rpow_nonneg r.hp.le _)
  have hlo := Field.early_lower w hM hM' (le_of_lt (lt_of_not_ge hact)) hR hJ
  let x := fun ω => (u v ω, fun j => u (N' v j) ω)
  have hu (z : V) : Measurable (u z) := ((hp z).1 0).mono (outside_sub _) le_rfl
  have hx : Measurable x := (hu v).prodMk (measurable_pi_lambda _ fun j => hu (N' v j))
  have hraw : (fun ω => (treeRow τ (x ω)).2.2.2.2) =ᵐ[μ] lowExteriorWeight N' v u τ 1 := by
    filter_upwards [hal] with ω hw
    have hθ : l/(1+l) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h₀ := hw.equation hl
    have hbox := treeRow_box τ (x:=x ω)
      ⟨⟨h₀.1.le,h₀.2.1.trans hθ⟩,fun j => ⟨(h₀.2.2.1 j).1.le,(h₀.2.2.1 j).2.1.trans hθ⟩⟩
    have hh : (treeRow τ (x ω)).2.2.2.2 ≤ 1 := hbox.2.2.2.2.2
    by_cases hi : τ < u v ω
    · simp [x,treeRow,lowExteriorWeight,hi]
    · have hh' : (∏ j, (1-upper τ (u (N' v j) ω))) ≤ 1 := by simpa [x,treeRow,hi] using hh
      simp [x,treeRow,lowExteriorWeight,hi,min_eq_right hh']
  let A := (d:ℝ)*∫ ω, (treeRow τ (x ω)).2.2.2.2 ∂μ
  have hA : A = R := congrArg ((d:ℝ)*·) (integral_congr_ae hraw)
  have hApos : 0 < A := by
    rw [hA]
    exact (rpow_pos_of_pos r.hp _).trans_le hR
  have hτ' : 0 < τ := (half_pos (rpow_pos_of_pos r.hp _)).trans_le hτ
  apply tail_early_count_of_approx h hx w hτ' hpos hfield hcut hclaim hS hB hlo hApos
  · filter_upwards [hal] with ω hw hi
    exact hw.tail_early_row r hl hl' hτ hi
  · apply hL1.trans' (le_of_eq _)
    apply congrArg ((d:ℝ)*·)
    apply integral_congr_ae
    filter_upwards [hraw] with ω hw
    change |(M/A)*(treeRow τ (x ω)).2.2.2.2-lower τ (u v ω)| =
      |M*(lowExteriorWeight N' v u τ 1 ω/R)-lower τ (u v ω)|
    rw [hA,hw]
    congr 1
    ring

end
end Transition.Band

#print axioms Transition.Band.tail_early_count_of_approx
#print axioms Transition.Band.Aligned.tail_early_row
#print axioms Transition.Band.tail_early_count
