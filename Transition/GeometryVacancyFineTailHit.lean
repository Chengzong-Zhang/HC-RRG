import Transition.GeometryVacancyFineTailVacancy

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy Field.Fine
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (G k) (σ k)} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

private def above (b z : ℝ) : ℝ := if b < z then 1 else 0

private theorem above_bounds (b z : ℝ) : 0 ≤ above b z ∧ above b z ≤ 1 := by
  unfold above
  split <;> norm_num

private theorem above_limit {b z : ℝ} {f : ℕ → ℝ}
    (h : Tendsto f atTop (𝓝 z)) (hno : z ≠ b) :
    Tendsto (fun k => above b (f k)) atTop (𝓝 (above b z)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hno with hlt|hgt
  · filter_upwards [h.eventually (gt_mem_nhds hlt)] with k hk
    simp [above, not_lt_of_ge hlt.le, not_lt_of_ge (show f k < b from hk).le]
  · filter_upwards [h.eventually (lt_mem_nhds hgt)] with k hk
    simp [above,hgt,show b < f k from hk]

private theorem above_continuousAt {b z : ℝ} (h : z ≠ b) : ContinuousAt (above b) z := by
  refine (show ContinuousAt (fun _ : ℝ => above b z) z from continuousAt_const).congr ?_
  rcases lt_or_gt_of_ne h with hlt|hgt
  · filter_upwards [gt_mem_nhds hlt] with y hy
    simp [above,not_lt_of_ge hlt.le,not_lt_of_ge (show y < b from hy).le]
  · filter_upwards [lt_mem_nhds hgt] with y hy
    simp [above,hgt,show b < y from hy]

def hitStar (d : ℕ) (τ η : ℝ) (z : Star d) : ℝ :=
  exteriorStar τ (Hit.M₀ d) z * min (∑ j, above η (z.2 j)) (20*L d)

private theorem hitStar_symmetric (τ η : ℝ) : NeighborSymmetric (hitStar d τ η) := by
  intro z e
  have he := exteriorTest_symmetric τ (Hit.M₀ d) 1 (some 1) z e
  simp only [exteriorTest,div_one,one_mul] at he
  unfold hitStar
  rw [he]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp e (fun j => above η (z.2 j))]

private theorem hitStar_continuousAt {τ η : ℝ} {z : Star d}
    (hτ : Nonatom τ z) (hη : Nonatom η z) : ContinuousAt (hitStar d τ η) z := by
  have hr : ContinuousAt (exteriorStar τ (Hit.M₀ d)) z := by
    have he : exteriorTest (d:=d) τ (Hit.M₀ d) 1 (some 1) = exteriorStar τ (Hit.M₀ d) :=
      funext fun _ => by simp [exteriorTest]
    rw [← he]
    exact exteriorTest_continuousAt (some 1) hτ.1 hτ.2
  have hsum : ContinuousAt (fun x : Star d => ∑ j, above η (x.2 j)) z :=
    tendsto_finset_sum univ (fun j _ => ((above_continuousAt (hη.2 j)).tendsto.comp
      (((continuous_apply j).comp continuous_snd).tendsto z)))
  exact hr.mul (hsum.min continuousAt_const)

private theorem hitStar_measurable {τ η : ℝ} (hcap : 0 ≤ Hit.M₀ d) :
    Measurable (hitStar d τ η) := by
  have hr (z : Star d) :
      exteriorStar τ (Hit.M₀ d) z = min (Hit.M₀ d) (treeRow τ z).2.2.2.2 := by
    by_cases he : τ < z.1 <;> simp [exteriorStar,treeRow,he,min_eq_right hcap]
  have hm : Measurable (exteriorStar τ (Hit.M₀ d) : Star d → ℝ) := by
    simp_rw [show exteriorStar τ (Hit.M₀ d) = fun z : Star d =>
      min (Hit.M₀ d) (treeRow τ z).2.2.2.2 from funext hr]
    exact measurable_const.min (treeRow_measurable τ).snd.snd.snd.snd
  have ha : Measurable (above η) :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  exact hm.mul ((Finset.measurable_sum _ fun j _ =>
    ha.comp ((measurable_pi_apply j).comp measurable_snd)).min measurable_const)

set_option maxHeartbeats 1000000 in
/-- The fine clipped vacancy hitting estimate on the same actual
tail star, for a higher strict cutoff. This includes the threshold
sets used to test the positive part of the field shortfall. -/
theorem CoverLimit.tail_fine_threshold_hit (hc : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) (hreg : ∀ k i, ((G k).neighborSet i).ncard = d)
    (q : Refined.Degree d) {l τ η : ℝ} (hl : 0 ≤ l) (hθ : l/(1+l) ≤ 0.5002)
    (hτη : τ ≤ η) (hpos : ∀ᶠ k in atTop, 0 < n k)
    (hclaim : ∀ᶠ k in atTop, Hit.Claim d (n k) (G k))
    (R : ℕ → ℕ) (x : (V → Bool) → Star d)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)))
    (hnoτ : ∀ᵐ ω ∂ν, Nonatom τ (x ω)) (hnoη : ∀ᵐ ω ∂ν, Nonatom η (x ω)) :
    let S := (d:ℝ)*∫ ω, above τ (x ω).1 ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (x ω).1 ∂ν
    let T := (d:ℝ)*∫ ω, above η (x ω).1 ∂ν
    S ≤ L d^4 → L d-0.1 ≤ B → B ≤ L d+2*log (L d) → T < 3*L d →
    (d:ℝ)*exp (-B)*((d:ℝ)*∫ ω, above η (x ω).1*(1-(x ω).1) ∂ν) - power d (-0.243) ≤
      (d:ℝ)*∫ ω, hitStar d τ η (x ω) ∂ν := by
  intro S B T hS hB hB' hT
  obtain ⟨φ,hφ,havg⟩ := hc.tail_symmetric_star_diagonal rev hreg hl R x
  let p (k : ℕ) := fieldMsg (G (φ k)) (σ (φ k)) l (R k)
  let Z (k : ℕ) := graphStar (G (φ k)) (hreg (φ k)) (p k)
  let H (k : ℕ) := level τ (p k)
  let Y (k : ℕ) := level η (p k)
  let w (k : ℕ) := upper τ ∘ p k
  have hL : 0 < L d := by linarith [q.hl]
  have hM₀ : 0 ≤ Hit.M₀ d := rpow_nonneg q.hp.le _
  have hM₀' : Hit.M₀ d ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
  have hi (b : ℝ) (hno : ∀ᵐ ω ∂ν, Nonatom b (x ω)) :
      Tendsto (fun k => (d:ℝ)*rateAvg (above b ∘ p k)) atTop
        (𝓝 ((d:ℝ)*∫ ω, above b (x ω).1 ∂ν)) := by
    exact (havg (above b ∘ Prod.fst) 1 (fun _ _ => rfl) zero_le_one
      (fun z _ _ => by rw [Function.comp_apply,abs_of_nonneg (above_bounds b z.1).1]
                       exact (above_bounds b z.1).2)
      (by filter_upwards [hlim,hno] with ω hw hn
          exact above_limit hw.fst_nhds hn.1)).const_mul _
  have hs' (b : ℝ) (hno : ∀ᵐ ω ∂ν, Nonatom b (x ω)) :
      Tendsto (fun k => (d:ℝ)*((level b (p k)).card:ℝ)/n (φ k)) atTop
        (𝓝 ((d:ℝ)*∫ ω, above b (x ω).1 ∂ν)) := by
    apply (hi b hno).congr
    intro k
    unfold rateAvg
    rw [← mul_div_assoc]
    apply congrArg (fun z : ℝ => (d:ℝ)*z/n (φ k))
    simp only [Function.comp_apply,above,sum_boole,level]
  have hS' := hs' τ hnoτ
  have hT' := hs' η hnoη
  have hB'₀ : Tendsto (fun k => Vacancy.mass d (w k)) atTop (𝓝 B) := by
    have hw (z : ℝ) : upper τ z = above τ z*z := by
      unfold upper above
      split <;> simp_all
    apply ((havg (fun z => upper τ z.1) 1 (fun _ _ => rfl) zero_le_one
      (fun z hz _ => by
        change |upper τ z.1| ≤ 1
        rw [hw,abs_of_nonneg (mul_nonneg (above_bounds τ _).1 hz.1)]
        exact mul_le_one₀ (above_bounds τ _).2 hz.1 hz.2)
      (by filter_upwards [hlim,hnoτ] with ω ht he
          simpa only [hw] using (above_limit ht.fst_nhds he.1).mul ht.fst_nhds)).const_mul (d:ℝ)).congr
    intro k
    change (d:ℝ)*rateAvg (w k) = _
    unfold rateAvg Vacancy.mass
    ring
  have hQ : Tendsto (fun k => Hit.unoccupied d (Y k) (w k)) atTop
      (𝓝 ((d:ℝ)*∫ ω, above η (x ω).1*(1-(x ω).1) ∂ν)) := by
    apply ((havg (fun z => above η z.1*(1-z.1)) 1 (fun _ _ => rfl) zero_le_one
      (fun z hz _ => by
        rw [abs_of_nonneg (mul_nonneg (above_bounds η _).1 (sub_nonneg.mpr hz.2))]
        exact mul_le_one₀ (above_bounds η _).2 (sub_nonneg.mpr hz.2) (sub_le_self _ hz.1))
      (by filter_upwards [hlim,hnoη] with ω ht he
          exact (above_limit ht.fst_nhds he.1).mul (ht.fst_nhds.const_sub 1))).const_mul (d:ℝ)).congr
    intro k
    change (d:ℝ)*rateAvg (fun i => above η (p k i)*(1-p k i)) = _
    unfold Hit.unoccupied rateAvg
    rw [← mul_div_assoc,mul_div_right_comm]
    apply congrArg (fun z : ℝ => (d:ℝ)/n (φ k)*z)
    simp only [above,ite_mul,one_mul,zero_mul,← sum_filter,Y,level]
    exact sum_congr rfl fun i hi => by
      have hh := (mem_filter.mp hi).2
      simp [w,upper,hτη.trans_lt hh]
  have hHit : Tendsto (fun k => (d:ℝ)*rateAvg (hitStar d τ η ∘ Z k)) atTop
      (𝓝 ((d:ℝ)*∫ ω, hitStar d τ η (x ω) ∂ν)) := by
    refine (havg (hitStar d τ η) (20*L d) (hitStar_symmetric τ η) (by positivity) ?_ ?_).const_mul _
    · intro z hz hrow
      have hr : 0 ≤ exteriorStar τ (Hit.M₀ d) z ∧ exteriorStar τ (Hit.M₀ d) z ≤ 1 := by
        unfold exteriorStar
        split
        · norm_num
        · exact ⟨le_min hM₀ (prod_nonneg fun j _ => by
            unfold upper
            split <;> linarith only [(hrow j).2]),(min_le_left _ _).trans hM₀'⟩
      have hs : 0 ≤ min (∑ j, above η (z.2 j)) (20*L d) :=
        le_min (sum_nonneg fun j _ => (above_bounds η _).1) (by positivity)
      rw [hitStar,abs_of_nonneg (mul_nonneg hr.1 hs)]
      exact (mul_le_of_le_one_left hs hr.2).trans (min_le_right _ _)
    · filter_upwards [hlim,hnoτ,hnoη] with ω hw ht he
      have hvac := ((exteriorTest_continuousAt (cap:=Hit.M₀ d) (R₀:=(1:ℝ))
        (some 1) ht.1 ht.2).tendsto.comp hw)
      have hs := tendsto_finset_sum univ fun j _ =>
        above_limit (((continuous_apply j).comp continuous_snd).tendsto _ |>.comp hw) (he.2 j)
      simpa only [hitStar,Function.comp_apply,exteriorTest,one_mul,div_one] using
        hvac.mul (hs.min (tendsto_const_nhds (x:=(20*L d))))
  have hscore (k : ℕ) (i : Fin (n (φ k))) :
      hitStar d τ η (Z k i) =
        Hit.R d (G (φ k)) (H k) (w k) i * min (degreeInto (G (φ k)) (Y k) i:ℝ) (20*L d) := by
    unfold hitStar Z
    rw [graphStar_sum]
    have hr : exteriorStar τ (Hit.M₀ d) (graphStar (G (φ k)) (hreg (φ k)) (p k) i) =
        Hit.R d (G (φ k)) (H k) (w k) i := by
      unfold exteriorStar Hit.R Vacancy.raw
      change (if τ < p k i then 0 else min (Hit.M₀ d)
        (∏ j, (1-upper τ ((graphStar (G (φ k)) (hreg (φ k)) (p k) i).2 j)))) = _
      rw [graphStar_prod _ _ _ _ (fun z : ℝ => 1-upper τ z)]
      by_cases hi : τ < p k i <;> simp [hi,H,level,w,Field.neighbors,min_comm,min_eq_left hM₀]
    rw [hr]
    have he : ∑ j ∈ Field.neighbors (G (φ k)) i, above η (p k j) =
        (degreeInto (G (φ k)) (Y k) i:ℝ) := by
      simp only [above,sum_boole]
      unfold degreeInto Field.neighbors Y level
      norm_cast
      apply congrArg Finset.card
      ext j
      simp [and_comm]
    rw [he]
  have hS₀ : S < 2*L d^4 := hS.trans_lt (by nlinarith only [pow_pos hL 4])
  have hB₀ : 0.9999992*L d < B := by linarith [q.hL]
  have hB₁ : B < 3*L d := by linarith only [hB',q.loghi,q.hL]
  have hfinite : ∀ᶠ k in atTop,
      (d:ℝ)*exp (-Vacancy.mass d (w k))*Hit.unoccupied d (Y k) (w k)-power d (-0.243) ≤
        (d:ℝ)*rateAvg (hitStar d τ η ∘ Z k) := by
    filter_upwards [hφ.eventually hpos,hφ.eventually hclaim,hS'.eventually (gt_mem_nhds hS₀),
      hT'.eventually (gt_mem_nhds hT),hB'₀.eventually (lt_mem_nhds hB₀),
      hB'₀.eventually (gt_mem_nhds hB₁)] with k hn hclaim' hs ht hbl hbu
    have hSfin : ((H k).card:ℝ) ≤ 2*Transition.N (n (φ k)) d*L d^4 := by
      have hp := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hs.le
      unfold Transition.N
      rw [show 2*((n (φ k):ℝ)/d)*L d^4 = ((2*L d^4)*(n (φ k):ℝ))/(d:ℝ) by ring]
      exact (le_div_iff₀ q.hp).mpr (by simpa only [mul_comm ((H k).card:ℝ)] using hp)
    have hTfin : (d:ℝ)*(Y k).card ≤ 3*L d*n (φ k) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp ht.le
    have hw (i : Fin (n (φ k))) : 0 ≤ w k i ∧ w k i ≤ 0.5002 := by
      have h := Field.msg_theta (G (φ k)) hl (σ (φ k)) (R k) i
      change 0 ≤ upper τ (p k i) ∧ upper τ (p k i) ≤ 0.5002
      unfold upper
      split
      · exact ⟨h.1,h.2.trans hθ⟩
      · norm_num
    have hsupp (i : Fin (n (φ k))) (hi : i ∉ H k) : w k i = 0 := by
      have hh : ¬ τ < p k i := fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
      simp [w,upper,hh]
    have hsub : Y k ⊆ H k := fun i hi => mem_filter.mpr ⟨mem_univ _,hτη.trans_lt (mem_filter.mp hi).2⟩
    have hhit := (hclaim'.2 (H k) (Y k) (w k) hSfin hsub hTfin hw hsupp hbl.le hbu.le).2.2
    simpa only [rateAvg,Function.comp_apply,hscore] using hhit
  have hExp : Tendsto (fun k => (d:ℝ)*Real.exp (-Vacancy.mass d (w k))) atTop
      (𝓝 ((d:ℝ)*Real.exp (-B))) := ((continuous_exp.tendsto (-B)).comp hB'₀.neg).const_mul _
  exact le_of_tendsto_of_tendsto ((hExp.mul hQ).sub_const _) hHit hfinite

/-- Threshold-marked hitting on an actual Gibbs posterior field. -/
theorem GibbsBalls.tail_fine_threshold_hit {a : Forward N} {l τ η : ℝ} {h₀ : 0 ≤ l}
    (h : GibbsBalls a ν l h₀) (hc : CoverLimit N v c ν id)
    (q : Refined.Degree d) (hl : 0 < l) (hθ : l/(1+l) ≤ 0.5002) (hτη : τ ≤ η)
    (hreg : ∀ k i, ((G k).neighborSet i).ncard = d)
    (hpos : ∀ᶠ k in atTop, 0 < n k)
    (hclaim : ∀ᶠ k in atTop, Hit.Claim d (n k) (G k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω))
    (hnt : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ)
    (hny : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ η) :
    let S := (d:ℝ)*∫ ω, (if τ < p v ω then (1:ℝ) else 0) ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂ν
    let T := (d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0) ∂ν
    S ≤ L d^4 → L d-0.1 ≤ B → B ≤ L d+2*log (L d) → T < 3*L d →
    (d:ℝ)*exp (-B)*((d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0)*(1-p v ω) ∂ν) -
      power d (-0.243) ≤
      (d:ℝ)*∫ ω, hitStar d τ η (p v ω,fun j => p (N v j) ω) ∂ν := by
  intro S B T hS hB hB' hT
  have hv : v ∈ radius N 1 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 1 v := in_radius N 0 v j (by simp [radius])
  have hbox (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans (hθ.trans (by norm_num))⟩
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites (radius N 1 v) p hp hbox
  let x (ω : V → Bool) : Star d := (p v ω, fun j => p (N v j) ω)
  let R := fun k => 2*φ k+2
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)) := by
    filter_upwards [hφ] with ω hw
    exact (hw v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw _ (hn j))
  have hno (β : ℝ) (hβ : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ β) :
      ∀ᵐ ω ∂ν, Nonatom β (x ω) := by
    filter_upwards [hβ v hv,ae_all_iff.mpr fun j => hβ (N v j) (hn j)] with ω hw hj
    exact ⟨hw,hj⟩
  exact hc.tail_fine_threshold_hit a.rev hreg q hl.le hθ hτη hpos hclaim R x hlim
    (hno τ hnt) (hno η hny) hS hB hB' hT

open Field.Fine.Refined in
set_option maxHeartbeats 900000 in
/-- The clipped threshold-hit test is admissible on the actual tail.
Its centering and local-equation errors use the same low mass. -/
theorem GibbsBalls.tail_fine_threshold_test {a : Forward N} {l τ η : ℝ} {h₀ : 0 ≤ l}
    (h : GibbsBalls a ν l h₀) (hc : CoverLimit N v c ν id)
    (q : Degree d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hreg : ∀ k i, ((G k).neighborSet i).ncard = d)
    (hcut : ∀ᶠ k in atTop, Cut.Estimate d (n k) (G k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω))
    (hτ : τ ≤ power d (-0.245))
    (hnt : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ)
    (hny : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ η) :
    let x := fun ω => (p v ω,fun j => p (N v j) ω)
    let u := fun ω => hitStar d τ η (x ω)
    let m := fun ω => lower τ (p v ω)
    let M := (d:ℝ)*∫ ω, m ω ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂ν
    let r := lowExteriorWeight N v p τ (Hit.M₀ d)
    let A := tailLowRow N v p τ
    let ξ := fineTailDefect N v p l τ
    L d-0.1 ≤ B →
    |(d:ℝ)*(∫ ω, r ω ∂ν)-d*exp (-B)| ≤ power d (-0.243) →
    (d:ℝ)*∫ ω, (r ω)^2 ∂ν ≤ power d (-0.492) →
    M ≤ 0.0002 → FineTailAdmissible d ν m →
    |(d:ℝ)*∫ ω, u ω*(A ω-M) ∂ν|+(d:ℝ)*∫ ω, u ω*ξ ω ∂ν ≤ 2*power d (-0.244) := by
  intro x u m M B r A ξ hB hrmean hrquad hM hmadm
  let D := power d (-0.245)
  let clip := fun t : ℝ => min D (max 0 t)
  let f := clip ∘ hitStar d τ η
  have hD : 0 ≤ D := rpow_nonneg q.hp.le _
  have hcap : 0 ≤ Hit.M₀ d := rpow_nonneg q.hp.le _
  have hL : 0 < L d := by linarith [q.hL]
  have hclip : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have hμ (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hx : Measurable x := (hμ v).prodMk (measurable_pi_lambda _ fun j => hμ (N v j))
  have hrmeas : Measurable r := by
    have hfun (ω : V → Bool) : r ω = min (Hit.M₀ d) (treeRow τ (x ω)).2.2.2.2 := by
      by_cases hh : τ < p v ω <;> simp [r,lowExteriorWeight,treeRow,x,hh,min_eq_right hcap]
    rw [show r = fun ω => min (Hit.M₀ d) (treeRow τ (x ω)).2.2.2.2 from funext hfun]
    exact measurable_const.min ((treeRow_measurable τ).comp hx).snd.snd.snd.snd
  have hrbox : ∀ᵐ ω ∂ν, 0 ≤ r ω ∧ r ω ≤ Hit.M₀ d := by
    filter_upwards [ha v] with ω hw
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    change 0 ≤ exteriorStar τ (Hit.M₀ d) (x ω) ∧ exteriorStar τ (Hit.M₀ d) (x ω) ≤ Hit.M₀ d
    unfold exteriorStar
    split
    · exact ⟨le_rfl,hcap⟩
    · refine ⟨le_min hcap (prod_nonneg fun j _ => ?_),min_le_left _ _⟩
      have hrow := ((hw.equation hl).2.2.1 j).2.1.trans hθ
      change 0 ≤ 1-upper τ (p (N v j) ω)
      unfold upper
      split <;> linarith
  have hur : ∀ᵐ ω ∂ν, 0 ≤ u ω ∧ u ω ≤ (20*L d)*r ω := by
    filter_upwards [hrbox] with ω hr
    have hcount : 0 ≤ min (∑ j, above η ((x ω).2 j)) (20*L d) :=
      le_min (sum_nonneg fun j _ => (above_bounds η _).1) (by positivity)
    change 0 ≤ r ω*min (∑ j, above η ((x ω).2 j)) (20*L d) ∧
      r ω*min (∑ j, above η ((x ω).2 j)) (20*L d) ≤ (20*L d)*r ω
    exact ⟨mul_nonneg hr.1 hcount,(mul_le_mul_of_nonneg_left (min_le_right _ _) hr.1).trans_eq (mul_comm _ _)⟩
  have hD' : 20*L d*Hit.M₀ d ≤ D := by
    simpa only [pow_one] using q.absorb (by decide : 1 ≤ 22)
      (by norm_num : (20:ℝ) ≤ 1000000000) (by norm_num : (0.0001:ℝ) ≤ 0.247-0.245)
  have hbox : ∀ᵐ ω ∂ν, 0 ≤ u ω ∧ u ω ≤ D := by
    filter_upwards [hur,hrbox] with ω hu hr
    exact ⟨hu.1,hu.2.trans ((mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans hD')⟩
  have heq : (fun ω => f (x ω)) =ᵐ[ν] u := by
    filter_upwards [hbox] with ω hu
    simp [f,clip,u,max_eq_right hu.1,min_eq_right hu.2]
  have hfmeas : Measurable f := hclip.measurable.comp (hitStar_measurable hcap)
  have hI (z : (V → Bool) → ℝ) (hz : Measurable z) (K : ℝ)
      (hb : ∀ᵐ ω ∂ν, 0 ≤ z ω ∧ z ω ≤ K) : Integrable z ν :=
    (integrable_const (μ:=ν) K).mono' hz.aestronglyMeasurable (hb.mono fun _ hw =>
      by simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2)
  have hrI := hI r hrmeas (Hit.M₀ d) hrbox
  have huI := hI u ((hitStar_measurable hcap).comp hx) D hbox
  have hrSqI := hI (fun ω => (r ω)^2) (hrmeas.pow_const 2) ((Hit.M₀ d)^2)
    (hrbox.mono fun _ hw => ⟨sq_nonneg _,pow_le_pow_left₀ hw.1 hw.2 2⟩)
  have huSqI := hI (fun ω => (u ω)^2) (((hitStar_measurable hcap).comp hx).pow_const 2) (D^2)
    (hbox.mono fun _ hw => ⟨sq_nonneg _,pow_le_pow_left₀ hw.1 hw.2 2⟩)
  have hR : (d:ℝ)*∫ ω, r ω ∂ν ≤ 3 := by
    have hbound := exp_le_exp.mpr (show -B ≤ -L d+0.1 by linarith)
    have hlog : exp (-L d) = (d:ℝ)⁻¹ := by rw [exp_neg,L,exp_log q.hp]
    rw [exp_add,hlog] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound q.hp.le
    rw [← mul_assoc,mul_inv_cancel₀ q.hp.ne',one_mul] at hmul
    have hsmall : exp (0.1:ℝ) ≤ 2 := by
      have hh := add_one_le_exp (-0.1)
      rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hh
      linarith
    have hpow : power d (-0.243) ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
    linarith only [(abs_le.mp hrmean).2,hmul,hsmall,hpow]
  have hU : FineTailAdmissible d ν u := by
    refine ⟨?_,?_⟩
    · have hh := integral_mono_ae huI (hrI.const_mul (20*L d)) (hur.mono fun _ hw => hw.2)
      rw [integral_const_mul] at hh
      have he := mul_le_mul_of_nonneg_left hh q.hp.le
      linarith only [he,mul_le_mul_of_nonneg_left hR (show 0 ≤ 20*L d by positivity),
        mul_le_mul_of_nonneg_right (show 6 ≤ L d by linarith [q.hL]) hL.le]
    · have hh := integral_mono_ae huSqI (hrSqI.const_mul ((20*L d)^2)) (hur.mono fun ω hw => by
        have he := pow_le_pow_left₀ hw.1 hw.2 2
        rwa [mul_pow] at he)
      rw [integral_const_mul] at hh
      have hd := mul_le_mul_of_nonneg_left hh q.hp.le
      have he := mul_le_mul_of_nonneg_left hrquad (sq_nonneg (20*L d))
      have hbudget := q.absorb (by decide : 2 ≤ 22) (by norm_num : (400:ℝ) ≤ 1000000000)
        (by norm_num : (0.0001:ℝ) ≤ 0.492-0.489)
      nlinarith only [hd,he,hbudget]
  have hfadm : FineTailAdmissible d ν (fun ω => f (x ω)) := by
    unfold FineTailAdmissible
    rw [integral_congr_ae heq,integral_congr_ae (heq.mono fun _ hw => congrArg (·^2) hw)]
    exact hU
  have hv : v ∈ radius N 1 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 1 v := in_radius N 0 v j (by simp [radius])
  have hcont : ∀ᵐ ω ∂ν, ContinuousAt f (x ω) := by
    filter_upwards [hnt v hv,hny v hv,ae_all_iff.mpr fun j => hnt _ (hn j),
      ae_all_iff.mpr fun j => hny _ (hn j)] with ω ht hy hnt' hny'
    exact hclip.continuousAt.comp_of_eq (hitStar_continuousAt ⟨ht,hnt'⟩ ⟨hy,hny'⟩) rfl
  have ht := h.tail_fine_test hc q hl hl' hreg hcut p hp ha hτ hnt f
    (fun z e => congrArg clip (hitStar_symmetric τ η z e)) hfmeas
    (fun z => ⟨le_min hD (le_max_left _ _),min_le_left _ _⟩) hcont hM hfadm hmadm
  change |(d:ℝ)*∫ ω, f (x ω)*(A ω-M) ∂ν|+(d:ℝ)*∫ ω, f (x ω)*ξ ω ∂ν ≤ _ at ht
  rw [integral_congr_ae (heq.mono fun _ hw => congrArg (fun z => z*_) hw),
    integral_congr_ae (heq.mono fun _ hw => congrArg (fun z => z*_) hw)] at ht
  exact ht

/-- Pass the affine vacancy inequality through the weighted test
without discarding the signed centered term. -/
theorem integrated_fine_vacancy_lower {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d F M E : ℝ} (hd : 0 ≤ d) (hF : 0 ≤ F)
    (u A ξ y : Ω → ℝ)
    (hu : Integrable u μ) (hA : Integrable (fun ω => u ω*(A ω-M)) μ)
    (hξ : Integrable (fun ω => u ω*ξ ω) μ) (hy : Integrable y μ)
    (hpoint : ∀ᵐ ω ∂μ, F*(u ω*(1-(A ω-M)-ξ ω)) ≤ y ω)
    (hcost : |d*∫ ω, u ω*(A ω-M) ∂μ|+d*∫ ω, u ω*ξ ω ∂μ ≤ E) :
    F*(d*(∫ ω, u ω ∂μ)-E) ≤ d*∫ ω, y ω ∂μ := by
  let v := fun ω => u ω-u ω*(A ω-M)-u ω*ξ ω
  have hvI : Integrable v μ := (hu.sub hA).sub hξ
  have hraw := integral_mono_ae (hvI.const_mul F) hy
    (hpoint.mono fun ω hw => by change F*(v ω) ≤ _; convert hw using 1; dsimp [v]; ring)
  change (∫ ω, F*(u ω-u ω*(A ω-M)-u ω*ξ ω) ∂μ) ≤ _ at hraw
  have hs : Integrable (fun ω => u ω-u ω*(A ω-M)) μ := hu.sub hA
  rw [integral_const_mul,integral_sub hs hξ,integral_sub hu hA] at hraw
  have hpoint' := mul_le_mul_of_nonneg_left hraw hd
  have hcost' : d*(∫ ω, u ω*(A ω-M) ∂μ)+d*(∫ ω, u ω*ξ ω ∂μ) ≤ E :=
    (add_le_add_right (le_abs_self _) _).trans hcost
  calc
    _ ≤ F*(d*(∫ ω, u ω ∂μ)-d*(∫ ω, u ω*(A ω-M) ∂μ)-d*(∫ ω, u ω*ξ ω ∂μ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcost']) hF
    _ = d*(F*((∫ ω, u ω ∂μ)-(∫ ω, u ω*(A ω-M) ∂μ)-(∫ ω, u ω*ξ ω ∂μ))) := by ring
    _ ≤ _ := hpoint'

/-- Exchange the root and its neighbor for the marked and low weights. -/
theorem GibbsBalls.tail_fine_hit_flip {a : Forward N} {l τ η : ℝ} {h₀ : 0 ≤ l}
    (h : GibbsBalls a ν l h₀) (hc : CoverLimit N v c ν id) (hl : 0 < l)
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω))
    (hnt : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ)
    (hny : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ η) :
    (∫ ω, above η (p v ω)*tailLowRow N v p τ ω ∂ν) =
      ∫ ω, lower τ (p v ω)*(∑ j, above η (p (N v j) ω)) ∂ν := by
  have hv : v ∈ radius N 1 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 1 v := in_radius N 0 v j (by simp [radius])
  have hbox (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ⟩
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites (radius N 1 v) p hp hbox
  let x (ω : V → Bool) : Star d := (p v ω,fun j => p (N v j) ω)
  let R := fun k => 2*φ k+2
  let clip : ℝ → ℝ := fun z => min 1 (max 0 z)
  let g : ℝ → ℝ := clip ∘ lower τ
  have hclip : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have hg (z : ℝ) : 0 ≤ g z ∧ g z ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hc₀ : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun k => coord (msgStar N v ω l (R k)) i) atTop (𝓝 (coord (x ω) i)) := by
    filter_upwards [hφ] with ω hw
    intro i
    cases i with
    | none => exact hw v hv
    | some j => exact hw (N v j) (hn j)
  have hca (b : ℝ) (hb : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ b) :
      ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (x ω) i ≠ b := by
    filter_upwards [hb v hv,ae_all_iff.mpr fun j => hb (N v j) (hn j)] with ω ht hj
    intro i
    cases i with
    | none => exact ht
    | some j => exact hj j
  have hF : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun k => above η (coord (msgStar N v ω l (R k)) i)) atTop
        (𝓝 (above η (coord (x ω) i))) := by
    filter_upwards [hc₀,hca η hny] with ω hw hη
    exact fun i => above_limit (hw i) (hη i)
  have hG : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun k => g (coord (msgStar N v ω l (R k)) i)) atTop (𝓝 (g (coord (x ω) i))) := by
    filter_upwards [hc₀,hca τ hnt] with ω hw hτ
    intro i
    have hp : Tendsto (fun k => lower τ (coord (msgStar N v ω l (R k)) i)) atTop
        (𝓝 (lower τ (coord (x ω) i))) := by
      have he (z : ℝ) : lower τ z = (1-above τ z)*z := by
        unfold lower above
        split <;> simp_all
      simpa only [← he] using ((above_limit (hw i) (hτ i)).const_sub 1).mul (hw i)
    exact (hclip.tendsto _).comp hp
  have heq (w : V) : (fun ω => g (p w ω)) =ᵐ[ν] fun ω => lower τ (p w ω) := by
    filter_upwards [hbox w] with ω hω
    unfold g clip Function.comp lower
    split
    · norm_num
    · simp [max_eq_right hω.1,min_eq_right hω.2]
  have he₁ : (fun ω => starCut (above η) g (x ω)) =ᵐ[ν]
      (fun ω => above η (p v ω)*tailLowRow N v p τ ω) := by
    filter_upwards [ae_all_iff.mpr fun j => heq (N v j)] with ω hw
    exact congrArg (fun z => above η (p v ω)*z) (sum_congr rfl fun j _ => hw j)
  have he₂ : (fun ω => starCut g (above η) (x ω)) =ᵐ[ν]
      (fun ω => lower τ (p v ω)*(∑ j, above η (p (N v j) ω))) := by
    filter_upwards [heq v] with ω hw
    exact congrArg (fun z => z*(∑ j, above η (p (N v j) ω))) hw
  have hflip := hc.tail_edge_flip a.rev (l:=l) (R:=R) (x:=x) (above η) g (above_bounds η) hg hF hG
  exact (integral_congr_ae he₁.symm).trans (hflip.trans (integral_congr_ae he₂))

open Field.Fine.Refined in
set_option maxHeartbeats 900000 in
/-- After the affine Gibbs comparison, the threshold-hit mass keeps the
same coefficient λ exp(-M) and the same normalized test error. -/
theorem GibbsBalls.tail_fine_threshold_affine {a : Forward N} {l τ η : ℝ} {h₀ : 0 ≤ l}
    (h : GibbsBalls a ν l h₀) (hc : CoverLimit N v c ν id)
    (q : Degree d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hreg : ∀ k i, ((G k).neighborSet i).ncard = d)
    (hcut : ∀ᶠ k in atTop, Cut.Estimate d (n k) (G k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω))
    (hτ : τ ≤ power d (-0.245))
    (hnt : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ)
    (hny : ∀ w ∈ radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ η) :
    let x := fun ω => (p v ω,fun j => p (N v j) ω)
    let u := fun ω => hitStar d τ η (x ω)
    let m := fun ω => lower τ (p v ω)
    let M := (d:ℝ)*∫ ω, m ω ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂ν
    let r := lowExteriorWeight N v p τ (Hit.M₀ d)
    let count := fun ω => ∑ j, above η (p (N v j) ω)
    L d-0.1 ≤ B →
    |(d:ℝ)*(∫ ω, r ω ∂ν)-d*exp (-B)| ≤ power d (-0.243) →
    (d:ℝ)*∫ ω, (r ω)^2 ∂ν ≤ power d (-0.492) →
    M ≤ 0.0002 → FineTailAdmissible d ν m →
    l*exp (-M)*((d:ℝ)*(∫ ω, u ω ∂ν)-2*power d (-0.244)) ≤
      (d:ℝ)*∫ ω, count ω*m ω ∂ν := by
  intro x u m M B r count hB hrmean hrquad hM hmadm
  let A := tailLowRow N v p τ
  let ξ := fineTailDefect N v p l τ
  have hL : 0 ≤ L d := zero_le_one.trans q.hl
  have hcap : 0 ≤ Hit.M₀ d := rpow_nonneg q.hp.le _
  have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hμ (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hx : Measurable x := (hμ v).prodMk (measurable_pi_lambda _ fun j => hμ (N v j))
  have hml (w : V) : Measurable (fun ω => lower τ (p w ω)) :=
    measurable_const.ite (measurableSet_lt measurable_const (hμ w)) (hμ w)
  have hAm : Measurable A := Finset.measurable_sum _ fun j _ => hml (N v j)
  have hξm : Measurable ξ := by
    unfold ξ fineTailDefect
    apply measurable_const.ite (measurableSet_lt measurable_const (hμ v))
    apply Measurable.sub _ hAm
    apply Real.measurable_log.comp
    exact (measurable_const.mul (Finset.measurable_prod _ fun j _ =>
      measurable_const.sub ((hμ (N v j)).ite
        (measurableSet_lt measurable_const (hμ (N v j))) measurable_const))).div (hμ v)
  have hcountm : Measurable count :=
    Finset.measurable_sum _ fun j _ =>
      measurable_const.ite (measurableSet_lt measurable_const (hμ (N v j))) measurable_const
  have hcount (ω : V → Bool) : 0 ≤ count ω ∧ count ω ≤ d :=
    ⟨sum_nonneg fun j _ => (above_bounds η (p (N v j) ω)).1,
      (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => (above_bounds η (p (N v j) ω)).2).trans_eq (by simp)⟩
  have hlowbox (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) : 0 ≤ lower τ z ∧ lower τ z ≤ 1 := by
    unfold lower
    split
    · norm_num
    · exact hz
  have hm : ∀ᵐ ω ∂ν, 0 ≤ m ω ∧ m ω ≤ 1 :=
    (ha v).mono fun _ hw => hlowbox _ ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ⟩
  have hA : ∀ᵐ ω ∂ν, 0 ≤ A ω ∧ A ω ≤ d := by
    filter_upwards [ha v] with ω hw
    have hn (j : Fin d) := hlowbox (p (N v j) ω) ⟨((hw.equation hl).2.2.1 j).1.le,
      ((hw.equation hl).2.2.1 j).2.1.trans hθ⟩
    exact ⟨sum_nonneg fun j _ => (hn j).1,
      (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => (hn j).2).trans_eq (by simp)⟩
  have hξ : ∀ᵐ ω ∂ν, 0 ≤ ξ ω ∧ ξ ω ≤ 8*power d (-0.245)*(L d+d) := by
    filter_upwards [ha v,hA] with ω hw hAω
    have hD : 0 ≤ 8*power d (-0.245) := mul_nonneg (by norm_num) (rpow_nonneg q.hp.le _)
    by_cases he : τ < p v ω
    · simp only [ξ,fineTailDefect,he,if_true,le_refl,true_and]
      exact mul_nonneg hD (add_nonneg hL q.hp.le)
    · obtain ⟨_,h₁,h₂⟩ := hw.fine_tail_low q hl hl' hτ (le_of_not_gt he)
      change 0 ≤ ξ ω ∧ ξ ω ≤ _
      simp only [ξ,fineTailDefect,he,if_false]
      exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_left hAω.2 _) hD)⟩
  have hu : ∀ᵐ ω ∂ν, 0 ≤ u ω ∧ u ω ≤ Hit.M₀ d*(20*L d) := by
    filter_upwards [ha v] with ω hw
    have hr : 0 ≤ exteriorStar τ (Hit.M₀ d) (x ω) ∧ exteriorStar τ (Hit.M₀ d) (x ω) ≤ Hit.M₀ d := by
      unfold exteriorStar
      split
      · exact ⟨le_rfl,hcap⟩
      · refine ⟨le_min hcap (prod_nonneg fun j _ => ?_),min_le_left _ _⟩
        have hrow := ((hw.equation hl).2.2.1 j).2.1.trans hθ
        change 0 ≤ 1-upper τ (p (N v j) ω)
        unfold upper
        split <;> linarith
    have ht := le_min (hcount ω).1 (show 0 ≤ 20*L d by positivity)
    exact ⟨mul_nonneg hr.1 ht,mul_le_mul hr.2 (min_le_right _ _) ht hcap⟩
  have hI (f : (V → Bool) → ℝ) (hf : Measurable f) (K : ℝ)
      (hbox : ∀ᵐ ω ∂ν, |f ω| ≤ K) : Integrable f ν :=
    (integrable_const (μ:=ν) K).mono' hf.aestronglyMeasurable
      (hbox.mono fun _ hw => by simpa only [Real.norm_eq_abs] using hw)
  have hum : Measurable u := (hitStar_measurable hcap).comp hx
  have huI := hI u hum (Hit.M₀ d*(20*L d))
    (hu.mono fun _ hw => by simpa only [abs_of_nonneg hw.1] using hw.2)
  have hA_I := hI (fun ω => u ω*(A ω-M)) (hum.mul (hAm.sub_const M))
    (Hit.M₀ d*(20*L d)*((d:ℝ)+|M|)) (by
      filter_upwards [hu,hA] with ω huω haω
      rw [abs_mul,abs_of_nonneg huω.1]
      have ht : |A ω-M| ≤ |A ω|+|M| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (A ω) 0 M
      have hl := ht.trans (add_le_add_right
        (by simpa only [abs_of_nonneg haω.1] using haω.2) |M|)
      exact mul_le_mul huω.2 hl (abs_nonneg _) (by positivity))
  have hξ_I := hI (fun ω => u ω*ξ ω) (hum.mul hξm)
    (Hit.M₀ d*(20*L d)*(8*power d (-0.245)*(L d+d))) (by
      filter_upwards [hu,hξ] with ω huω hξω
      rw [abs_mul,abs_of_nonneg huω.1,abs_of_nonneg hξω.1]
      exact mul_le_mul huω.2 hξω.2 hξω.1 (by positivity))
  have hy_I := hI (fun ω => count ω*m ω) (hcountm.mul (hml v)) (d:ℝ) (by
    filter_upwards [hm] with ω hmω
    rw [abs_of_nonneg (mul_nonneg (hcount ω).1 hmω.1)]
    exact (mul_le_of_le_one_right (hcount ω).1 hmω.2).trans (hcount ω).2)
  have hfpt : ∀ᵐ ω ∂ν, l*exp (-M)*(u ω*(1-(A ω-M)-ξ ω)) ≤ count ω*m ω := by
    filter_upwards [ha v,hm] with ω hw hmω
    have hh := hw.fine_tail_affine_lower (M:=M) q hl hl' hτ hcap
    have hc₀ : 0 ≤ min (count ω) (20*L d) := le_min (hcount ω).1 (by positivity)
    have hstep := mul_le_mul_of_nonneg_right hh hc₀
    refine (le_of_eq ?_).trans (hstep.trans ?_)
    · change l*exp (-M)*(u ω*(1-(A ω-M)-ξ ω)) = _
      dsimp only [u,hitStar,x,ξ,fineTailDefect,A,tailLowRow,count]
      ring
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hmω.1).trans_eq (mul_comm _ _)
  have ht := h.tail_fine_threshold_test hc q hl hl' hreg hcut p hp ha hτ hnt hny
    hB hrmean hrquad hM hmadm
  exact integrated_fine_vacancy_lower q.hp.le (mul_nonneg hl.le (exp_nonneg _))
    u A ξ (fun ω => count ω*m ω) huI hA_I hξ_I hy_I hfpt ht

/-- The pointwise high-site test of neighboring low mass on a Gibbs star. -/
theorem Aligned.tail_fine_row_bound {l τ : ℝ} {x : Star d}
    (h : Aligned l x) (hl : 0 < l) :
    (∑ j, lower τ (x.2 j)) ≤ (1-x.1)*Field.z l x.1 := by
  have he := h.equation hl
  have hθ : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs : 0 < 1-x.1 := sub_pos.mpr (he.2.1.trans_lt hθ)
  rw [he.2.2.2,mul_sum]
  apply sum_le_sum
  intro j _
  have hrow := he.2.2.1 j
  have h₁ : 0 < 1-x.2 j/(1-x.1) := sub_pos.mpr ((div_lt_one hs).mpr (by linarith only [hrow.2.2]))
  have h₂ : x.2 j/(1-x.1) ≤ Field.phi x.1 (x.2 j) := by
    unfold Field.phi
    linarith only [log_le_sub_one_of_pos h₁]
  refine le_trans ?_ (((div_le_iff₀ hs).mp h₂).trans_eq (mul_comm _ _))
  unfold lower
  split
  · exact hrow.1.le
  · exact le_rfl

set_option maxHeartbeats 500000 in
/-- The marked mass inequality bounds the integrated local field
shortfall at any threshold whose effective field is below M. -/
theorem tail_fine_threshold_shortfall {l τ η M E : ℝ} (q : Field.Fine.Refined.Degree d)
    (hl : 0 < l) (hθ : l/(1+l) ≤ 0.5001) (hη : 0 < η) (hη' : Field.z l η ≤ M)
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ᵐ ω ∂ν, Aligned l (p v ω,fun j => p (N v j) ω)) :
    let b := fun ω => (if η < p v ω then (1:ℝ) else 0)
    let A := tailLowRow N v p τ
    M*((d:ℝ)*∫ ω, b ω*(1-p v ω) ∂ν)-E ≤ (d:ℝ)*∫ ω, b ω*A ω ∂ν →
    0.499*((d:ℝ)*∫ ω, b ω*(M-Field.z l (p v ω)) ∂ν) ≤ E := by
  intro b A hhit
  let δ := fun ω => b ω*(M-Field.z l (p v ω))
  have hμ (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hb : Measurable b :=
    measurable_const.ite (measurableSet_lt measurable_const (hμ v)) measurable_const
  have hAm : Measurable A := Finset.measurable_sum _ fun j _ =>
    measurable_const.ite (measurableSet_lt measurable_const (hμ (N v j))) (hμ (N v j))
  have hz : Measurable (fun ω => Field.z l (p v ω)) :=
    Real.measurable_log.comp ((measurable_const.mul (measurable_const.sub (hμ v))).div (hμ v))
  have hbI : Integrable (fun ω => b ω*(1-p v ω)) ν := by
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' (hb.mul (measurable_const.sub (hμ v))).aestronglyMeasurable
    filter_upwards [ha] with ω hw
    have he := hw.equation hl
    have h₁ : p v ω ≤ 1 := he.2.1.trans (hθ.trans (by norm_num))
    by_cases h : η < p v ω
    · simp [b,h,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁),he.1.le]
    · simp [b,h]
  have hAI : Integrable (fun ω => b ω*A ω) ν := by
    refine (integrable_const (μ:=ν) (d:ℝ)).mono' (hb.mul hAm).aestronglyMeasurable ?_
    filter_upwards [ha] with ω hw
    have he := hw.equation hl
    have hrow (j : Fin d) : 0 ≤ lower τ (p (N v j) ω) ∧ lower τ (p (N v j) ω) ≤ 1 := by
      unfold lower
      split
      · norm_num
      · exact ⟨(he.2.2.1 j).1.le,(he.2.2.1 j).2.1.trans (hθ.trans (by norm_num))⟩
    by_cases h : η < p v ω
    · simp only [b,h,if_true,one_mul,Real.norm_eq_abs,abs_of_nonneg
        (show 0 ≤ A ω from sum_nonneg fun j _ => (hrow j).1)]
      exact (sum_le_sum (g:=fun _ => (1:ℝ)) (fun j _ => (hrow j).2)).trans_eq (by simp)
    · simpa [b,h] using q.hp.le
  have hlocal : ∀ᵐ ω ∂ν, (0 ≤ δ ω ∧ δ ω ≤ max 0 M) ∧
      0.499*δ ω + b ω*A ω ≤ M*(b ω*(1-p v ω)) := by
    filter_upwards [ha] with ω hw
    by_cases h : η < p v ω
    · have he := hw.equation hl
      have hz₀ : 0 ≤ Field.z l (p v ω) := by
        rw [he.2.2.2]
        exact sum_nonneg fun j _ => (he.2.2.1 j).1.le.trans
          (Field.phi_lower he.1.le (he.2.2.1 j).1.le (he.2.2.1 j).2.2)
      have hsub : 0 ≤ (p v ω-η)/(p v ω+η) := div_nonneg (sub_nonneg.mpr h.le)
        (add_pos he.1 hη).le
      have hzM : Field.z l (p v ω) ≤ M := by
        linarith only [hη',hsub,Field.z_order hl hη h.le (he.2.1.trans_lt (hθ.trans_lt (by norm_num)))]
      have hgap : 0.499 ≤ 1-p v ω := by linarith only [he.2.1,hθ]
      simp only [δ,b,h,if_true,one_mul]
      refine ⟨⟨sub_nonneg.mpr hzM,(sub_le_self _ hz₀).trans (le_max_right _ _)⟩,?_⟩
      have hc := hw.tail_fine_row_bound (τ:=τ) hl
      change A ω ≤ (1-p v ω)*Field.z l (p v ω) at hc
      linarith only [hc,mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr hzM)]
    · simp [δ,b,h]
  have hδI : Integrable δ ν :=
    (integrable_const (μ:=ν) (max 0 M)).mono' (hb.mul (measurable_const.sub hz)).aestronglyMeasurable
      (hlocal.mono fun _ hw => by simpa only [Real.norm_eq_abs,abs_of_nonneg hw.1.1] using hw.1.2)
  have hs := integral_mono_ae ((hδI.const_mul 0.499).add hAI) (hbI.const_mul M)
    (hlocal.mono fun _ hw => hw.2)
  change (∫ ω, 0.499*δ ω+b ω*A ω ∂ν) ≤ ∫ ω, M*(b ω*(1-p v ω)) ∂ν at hs
  rw [integral_add (hδI.const_mul 0.499) hAI,integral_const_mul,integral_const_mul] at hs
  have hs' := mul_le_mul_of_nonneg_left hs q.hp.le
  change 0.499*((d:ℝ)*∫ ω, δ ω ∂ν) ≤ E
  linarith only [hs',hhit]

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_fine_threshold_hit
#print axioms Transition.Band.GibbsBalls.tail_fine_threshold_hit
#print axioms Transition.Band.GibbsBalls.tail_fine_threshold_test
#print axioms Transition.Band.integrated_fine_vacancy_lower
#print axioms Transition.Band.GibbsBalls.tail_fine_hit_flip
#print axioms Transition.Band.GibbsBalls.tail_fine_threshold_affine
#print axioms Transition.Band.tail_fine_threshold_shortfall
