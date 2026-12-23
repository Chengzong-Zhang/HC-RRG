import Transition.GeometryVacancyFieldTailMass
import Transition.GeometryVacancyFieldTailGoodFinite
import Transition.GeometryVacancyFieldTailRegimes

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy
open scoped Topology

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}
  {τ β : ℝ} {x : Ω → Star d}

private theorem row_mean_limit (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (f : Row → ℝ) (hf : Continuous f) :
    Tendsto (fun k => (d:ℝ)*rateAvg (f ∘ graphRow (G k) τ (p k))) atTop
      (𝓝 ((d:ℝ)*∫ ω, f (treeRow τ (x ω)) ∂ν)) := by
  have h₀ := h f hf
  rw [integral_map (f:=fun z => f (treeRow τ z)) hx.aemeasurable
    (hf.measurable.comp (treeRow_measurable τ)).aestronglyMeasurable] at h₀
  exact h₀.const_mul _

private def violationScore (m s : ℝ) (z : Row) : ℝ :=
  (1-z.1)*(m-s) - z.2.2.2.1

private theorem continuous_violationScore (m s : ℝ) : Continuous (violationScore m s) :=
  ((continuous_const.sub continuous_fst).mul continuous_const).sub
    continuous_snd.snd.snd.fst

/-- Strict violations pass through the empirical row limit, even when
the violation boundary itself has positive probability. -/
theorem tail_open_violations (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (hτ : 0 < τ) {m s bound : ℝ} (hs : 0 < s)
    (hu : ∀ᶠ k in atTop, ∀ i, p k i ≤ 1)
    (hm : Tendsto (fun k => Field.M d (univ.filter fun i => τ < p k i) (p k)) atTop (𝓝 m))
    (hf : ∀ᶠ k in atTop,
      let H := univ.filter fun i => τ < p k i
      (d:ℝ)/(n k:ℝ)*((H.filter fun i => Field.row (G k) (Field.low (· ∈ H) (p k)) i <
        (1-p k i)*(Field.M d H (p k)-s/2)).card:ℝ) ≤ bound) :
    (d:ℝ) * (∫ ω, (if τ < (x ω).1 ∧ 0 < violationScore m s (treeRow τ (x ω))
      then (1:ℝ) else 0) ∂ν) ≤ bound := by
  let a : Row → ℝ := fun z => min 1 (max 0 (z.1/τ))
  let f (r : ℕ) (z : Row) := a z * Field.Fine.ramp 1 0 r (violationScore m s z+1)
  have ha : Continuous a := continuous_const.min (continuous_const.max (continuous_fst.div_const τ))
  have haf (z : Row) : 0 ≤ a z ∧ a z ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hcont (r : ℕ) : Continuous (f r) := by
    unfold f Field.Fine.ramp
    exact ha.mul (((continuous_const.mul (((continuous_violationScore m s).add
      continuous_const).sub continuous_const)).sub continuous_const).max continuous_const
        |>.min continuous_const)
  have hfixed r : (d:ℝ) * (∫ ω, f r (treeRow τ (x ω)) ∂ν) ≤ bound := by
    apply le_of_tendsto (row_mean_limit h hx (f r) (hcont r))
    filter_upwards [hf,hu,hm.eventually (lt_mem_nhds (show m-s/2 < m by linarith))] with k hk hpk hkM
    let H := univ.filter fun i => τ < p k i
    let Y := H.filter fun i => Field.row (G k) (Field.low (· ∈ H) (p k)) i <
        (1-p k i)*(Field.M d H (p k)-s/2)
    have hpw (i : Fin (n k)) :
        (lower τ ∘ p k) i = Field.low (· ∈ H) (p k) i := by simp [H,lower,Field.low]
    have hrow (i : Fin (n k)) :
        rateAdj (G k) (lower τ ∘ p k) i = Field.row (G k) (Field.low (· ∈ H) (p k)) i := by
      simp only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,Field.row,Field.neighbors]
      exact sum_congr rfl fun j _ => hpw j
    have hle (i : Fin (n k)) : f r (graphRow (G k) τ (p k) i) ≤
        (if i ∈ Y then 1 else 0) := by
      split
      · exact mul_le_one₀ (haf _).2 (Field.Fine.ramp_unit _ _ _ _).1 (Field.Fine.ramp_unit _ _ _ _).2
      next hi =>
        by_cases hH : i ∈ H
        · have hg : τ < p k i := (mem_filter.mp hH).2
          have hscore : violationScore m s (graphRow (G k) τ (p k) i) ≤ 0 := by
            have hrow' : (1-p k i)*(Field.M d H (p k)-s/2) ≤
                Field.row (G k) (Field.low (· ∈ H) (p k)) i := by
              exact le_of_not_gt fun hv => hi (mem_filter.mpr ⟨hH,hv⟩)
            have hh := mul_le_mul_of_nonneg_left
              (show m-s ≤ Field.M d H (p k)-s/2 by linarith [hkM.le]) (sub_nonneg.mpr (hpk i))
            simpa [violationScore,graphRow,upper,hg,hrow] using sub_nonpos.mpr (hh.trans hrow')
          have hz : (r:ℝ)*violationScore m s (graphRow (G k) τ (p k) i) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hscore
          simp [f,Field.Fine.ramp,max_eq_right hz]
        · have hg : ¬ τ < p k i := fun ht => hH (mem_filter.mpr ⟨mem_univ _,ht⟩)
          simp [f,a,graphRow,upper,hg]
    have hsum := sum_le_sum (s:=univ) (fun i _ => hle i)
    rw [sum_boole] at hsum
    simp only [filter_mem_eq_inter,univ_inter] at hsum
    unfold rateAvg
    rw [← mul_div_assoc, mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hk
  have hdom : Tendsto (fun r => ∫ ω, f r (treeRow τ (x ω)) ∂ν) atTop
      (𝓝 (∫ ω, (if τ < (x ω).1 ∧ 0 < violationScore m s (treeRow τ (x ω))
        then (1:ℝ) else 0) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun r => ((hcont r).measurable.comp ((treeRow_measurable τ).comp hx)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro r
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (haf _).1 (Field.Fine.ramp_unit _ _ _ _).1)]
        exact mul_le_one₀ (haf _).2 (Field.Fine.ramp_unit _ _ _ _).1 (Field.Fine.ramp_unit _ _ _ _).2
    · exact Eventually.of_forall fun ω => by
        have hh := (Field.Fine.ramp_limit (a:=1) (j:=0) one_pos le_rfl
          (violationScore m s (treeRow τ (x ω))+1)).const_mul (a (treeRow τ (x ω)))
        by_cases ht : τ < (x ω).1
        · have hdiv : 1 ≤ (x ω).1/τ := (le_div_iff₀ hτ).mpr (by simpa using ht.le)
          have ha₁ : a (treeRow τ (x ω)) = 1 := by
            change min 1 (max 0 (upper τ (x ω).1/τ)) = 1
            rw [upper,if_pos ht,min_eq_left (hdiv.trans (le_max_right _ _))]
          simpa [f,ha₁,ht] using hh
        · have ha₀ : a (treeRow τ (x ω)) = 0 := by simp [a,treeRow,upper,ht]
          simp [f,ha₀,ht]
  exact le_of_tendsto (hdom.const_mul (d:ℝ)) (Eventually.of_forall hfixed)

set_option maxHeartbeats 1200000 in
/-- Transfer the finite profile bound using the actual L¹ comparison.
All means and the comparison ratio are computed on the same row law. -/
theorem tail_good_of_approx (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (w : Field.Wide d β) (hτ : 0 < τ)
    (hpos : ∀ᶠ k in atTop, 0 < n k) (hp : ∀ k i, 0 < p k i ∧ p k i ≤ 0.514)
    (hcut : ∀ᶠ k in atTop, CriticalCut 1000 (1/2) d (G k))
    (hclaim : ∀ᶠ k in atTop, Vacancy.Claim d β (n k) (G k)) :
    let S := (d:ℝ)*∫ ω, (if τ < (x ω).1 then (1:ℝ) else 0) ∂ν
    let B := (d:ℝ)*∫ ω, (treeRow τ (x ω)).1 ∂ν
    let M := (d:ℝ)*∫ ω, (treeRow τ (x ω)).2.1 ∂ν
    let R := (d:ℝ)*∫ ω, min (treeRow τ (x ω)).2.2.2.2 (trunc d β) ∂ν
    S < 10*L d → 0.985*L d ≤ B → B ≤ (1+β/5)*L d → M ≤ 2*L d → 0 < R →
    (d:ℝ)*∫ ω, |(M/R)*min (treeRow τ (x ω)).2.2.2.2 (trunc d β) -
      (treeRow τ (x ω)).2.1| ∂ν ≤ power d (-β/5) →
    (d:ℝ)*∫ ω, (if τ < (x ω).1 ∧
      (treeRow τ (x ω)).2.2.2.1 < (1-(x ω).1)*(M-√(y d β))
      then (1:ℝ) else 0) ∂ν ≤ 2*y d β := by
  intro S B M R hS hB hB' hM hR htest
  let H (k : ℕ) := univ.filter fun i => τ < p k i
  let b (k : ℕ) := Field.B d (H k) (p k)
  let m (k : ℕ) := Field.M d (H k) (p k)
  let t := trunc d β
  let r (k : ℕ) := (d:ℝ)*rateAvg (fun i => min (graphRow (G k) τ (p k) i).2.2.2.2 t)
  have ht : 0 ≤ t := rpow_nonneg w.toReady.hp.le _
  have hhigh (k : ℕ) : (upper τ ∘ p k) = Field.high (· ∈ H k) (p k) := by
    ext i
    simp [H,upper,Field.high]
  have hlow (k : ℕ) : (lower τ ∘ p k) = Field.low (· ∈ H k) (p k) := by
    ext i
    simp [H,lower,Field.low]
  have hb : Tendsto b atTop (𝓝 B) := by
    apply (row_mean_limit h hx Prod.fst continuous_fst).congr
    intro k
    change (d:ℝ)*rateAvg (upper τ ∘ p k) = _
    rw [hhigh]
    unfold rateAvg b Field.B Vacancy.mass
    ring
  have hm : Tendsto m atTop (𝓝 M) := by
    apply (row_mean_limit h hx (fun z => z.2.1) continuous_snd.fst).congr
    intro k
    change (d:ℝ)*rateAvg (lower τ ∘ p k) = _
    rw [hlow]
    unfold rateAvg m Field.M Vacancy.mass
    ring
  have hr : Tendsto r atTop (𝓝 R) :=
    row_mean_limit h hx _ (continuous_snd.snd.snd.snd.min continuous_const)
  have hs : Tendsto (fun k => (d:ℝ)*((H k).card:ℝ)/n k) atTop (𝓝 S) := by
    let f : Row → ℝ := fun z => min 1 (z.1/τ)
    have he (z : Star d) : f (treeRow τ z) = if τ < z.1 then 1 else 0 := by
      by_cases hz : τ < z.1
      · have hdv : 1 ≤ z.1/τ := (le_div_iff₀ hτ).mpr (by simpa using hz.le)
        simp [f,treeRow,upper,hz,min_eq_left hdv]
      · simp [f,treeRow,upper,hz]
    have hh := row_mean_limit h hx f (continuous_const.min (continuous_fst.div_const τ))
    simp_rw [he] at hh
    apply hh.congr
    intro k
    unfold rateAvg
    rw [← mul_div_assoc]
    apply congrArg (fun z : ℝ => (d:ℝ)*z/n k)
    change ∑ i, f (graphRow (G k) τ (p k) i) = _
    calc
      _ = ∑ i : Fin (n k), (if i ∈ H k then (1:ℝ) else 0) :=
        sum_congr rfl fun i _ => by simpa [f,graphRow,treeRow,H] using he (p k i, fun _ => 0)
      _ = _ := by rw [sum_boole,filter_mem_eq_inter,univ_inter]
  let e (k : ℕ) := (d:ℝ) * rateAvg (fun i =>
    |(M/R)*min (graphRow (G k) τ (p k) i).2.2.2.2 t - (graphRow (G k) τ (p k) i).2.1|)
  have he := row_mean_limit h hx
    (fun z => |(M/R)*min z.2.2.2.2 t-z.2.1|)
    ((continuous_const.mul (continuous_snd.snd.snd.snd.min continuous_const)).sub
      continuous_snd.fst).abs
  have hratio := (hm.div hr hR.ne').sub_const (M/R)
  have hratio' := (hratio.abs.const_mul ((d:ℝ)*t))
  rw [sub_self,abs_zero,mul_zero] at hratio'
  have hε : 0 < power d (-β/5) := rpow_pos_of_pos w.toReady.hp _
  have hsmall : ∀ᶠ k in atTop, e k + ((d:ℝ)*t)*|m k/r k-M/R| < 2*power d (-β/5) := by
    have hall := he.add hratio'
    rw [add_zero] at hall
    exact hall.eventually (gt_mem_nhds (htest.trans_lt (by linarith)))
  have hL : 0 < L d := by linarith [w.toReady.hL]
  have hMM : M < 3*L d := hM.trans_lt (by linarith)
  have hbound : ∀ᶠ k in atTop,
      (d:ℝ)/(n k:ℝ)*(((H k).filter fun i => Field.row (G k) (Field.low (· ∈ H k) (p k)) i <
        (1-p k i)*(m k-√(y d β)/2)).card:ℝ) ≤ 2*y d β := by
    filter_upwards [hpos,hcut,hclaim,hsmall,
      hs.eventually (gt_mem_nhds hS),
      hb.eventually (lt_mem_nhds ((show 0.984*L d < 0.985*L d by linarith).trans_le hB)),
      hb.eventually (gt_mem_nhds (hB'.trans_lt (mul_lt_mul_of_pos_right
        (show 1+β/5 < 1+β/4 by linarith [w.toReady.pos]) hL))),
      hm.eventually (gt_mem_nhds hMM)] with k hnk hck hvk hE hSk hBk hBk' hMk
    have hρ : 0 < (d:ℝ)/(n k:ℝ) := div_pos w.toReady.hp (Nat.cast_pos.mpr hnk)
    have hSk' : ((H k).card:ℝ) ≤ 10*N (n k) d*L d := by
      have hh : (d:ℝ)*((H k).card:ℝ) ≤ (10*L d)*(n k:ℝ) :=
        (div_le_iff₀ (by positivity)).mp hSk.le
      unfold N
      rw [show 10*((n k:ℝ)/d)*L d = ((10*L d)*(n k:ℝ))/(d:ℝ) by ring]
      exact (le_div_iff₀ w.toReady.hp).mpr (by simpa [mul_comm] using hh)
    let A := Field.exteriorVacancy (G k) (H k) (p k) t
    let P := Field.exteriorWeight (H k) (p k)
    have hv (i : Outside (H k)) :
        min (graphRow (G k) τ (p k) i.val).2.2.2.2 t = A i := by
      simp only [A,Field.exteriorVacancy,graphRow,H,hhigh]
    have hz (i : Fin (n k)) (hi : i ∈ H k) :
        min (graphRow (G k) τ (p k) i).2.2.2.2 t = 0 ∧
          (graphRow (G k) τ (p k) i).2.1 = 0 := by
      have hi' : τ < p k i := (mem_filter.mp hi).2
      simp [graphRow,H,lower,Vacancy.raw,hi',min_eq_left ht]
    have hRk : r k = Field.scaled ((d:ℝ)/(n k:ℝ)) A := by
      unfold r rateAvg Field.scaled
      rw [← mul_div_assoc, mul_div_right_comm]
      congr 1
      calc
        _ = ∑ i, if i ∉ H k then min (graphRow (G k) τ (p k) i).2.2.2.2 t else 0 := by
          exact sum_congr rfl fun i _ => by
            by_cases hi : i ∈ H k
            · simp [hi,(hz i hi).1]
            · simp [hi]
        _ = _ := (outside_sum _ _).trans (sum_congr rfl fun i _ => hv i)
    have hMk' : m k = Field.scaled ((d:ℝ)/(n k:ℝ)) P :=
      (Field.weight_mass (H:=H k) (p k)).symm
    have hcompare (i : Outside (H k)) : Field.comparison A P i = (m k/r k)*A i := by
      rw [hMk',hRk,Field.comparison,Field.scaled,Field.scaled,mul_div_mul_left _ _ hρ.ne']
    have hlim (i : Outside (H k)) : |Field.comparison A P i-P i| ≤
        |(M/R)*A i-P i| + t*|m k/r k-M/R| := by
      have hA : 0 ≤ A i := by
        rw [← hv]
        apply le_min _ ht
        have hi : (i:Fin (n k)) ∉ univ.filter (fun j => τ < p k j) := i.property
        simp only [graphRow,Vacancy.raw,if_pos hi]
        apply prod_nonneg
        intro j _
        change 0 ≤ 1 - upper τ (p k j)
        unfold upper
        split
        · linarith [(hp k j).2]
        · norm_num
      have hAt : A i ≤ t := min_le_right _ _
      rw [hcompare,show m k/r k*A i-P i = ((M/R)*A i-P i)+(m k/r k-M/R)*A i by ring]
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul,abs_of_nonneg hA,mul_comm]
      exact mul_le_mul_of_nonneg_right hAt (abs_nonneg _)
    have hsum := sum_le_sum (s:=univ) (fun i _ => hlim i)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
    have heq : e k = ((d:ℝ)/(n k:ℝ))*∑ i, |(M/R)*A i-P i| := by
      unfold e rateAvg
      rw [← mul_div_assoc,mul_div_right_comm]
      congr 1
      let f (i : Fin (n k)) :=
        |(M/R)*min (graphRow (G k) τ (p k) i).2.2.2.2 t - (graphRow (G k) τ (p k) i).2.1|
      change ∑ i, f i = _
      calc
        _ = ∑ i, if i ∉ H k then f i else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ H k
          · simp [f,hi,(hz i hi).1,(hz i hi).2]
          · simp [hi]
        _ = _ := by
          rw [outside_sum]
          apply sum_congr rfl
          intro i _
          have hlow' : ¬ τ < p k i.val := fun hh => i.property (mem_filter.mpr ⟨mem_univ _,hh⟩)
          have hlow₁ : (graphRow (G k) τ (p k) i.val).2.1 = p k i.val := by
            simp [graphRow,lower,hlow']
          dsimp only [f]
          rw [hv i,hlow₁]
          rfl
    have hcard : ((Fintype.card (Outside (H k)) : ℕ):ℝ) ≤ n k := by
      have hnat := Fintype.card_le_of_injective
        (fun i : Outside (H k) => i.val) Subtype.val_injective
      rw [Fintype.card_fin] at hnat
      exact_mod_cast hnat
    have hterm : (d:ℝ)/(n k:ℝ)*((Fintype.card (Outside (H k)):ℝ)*
        (t*|m k/r k-M/R|)) ≤ ((d:ℝ)*t)*|m k/r k-M/R| := by
      calc
        _ ≤ (d:ℝ)/(n k:ℝ)*((n k:ℝ)*(t*|m k/r k-M/R|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hρ.le
        _ = _ := by field_simp; ring
    have hErr : Field.scaled ((d:ℝ)/(n k:ℝ))
        (fun i => |Field.comparison A P i-P i|) ≤ 2*power d (-β/5) := by
      unfold Field.scaled
      apply (mul_le_mul_of_nonneg_left hsum hρ.le).trans
      rw [mul_add,← heq]
      exact (add_le_add_left hterm _).trans hE.le
    have hgood := Field.good_with_test_slack w hnk hck hvk (hp k) hSk' hBk.le hBk'.le hMk.le hErr
    refine (mul_le_mul_of_nonneg_left hgood hρ.le).trans_eq ?_
    unfold N
    field_simp [w.toReady.hp.ne', Nat.cast_ne_zero.mpr hnk.ne']
    <;> ring
  have hy : 0 < y d β := rpow_pos_of_pos w.toReady.hp _
  have ho := tail_open_violations h hx hτ (sqrt_pos.mpr hy)
    (Eventually.of_forall fun k i => (hp k i).2.trans (by norm_num)) hm hbound
  exact ho.trans_eq' (congrArg (fun z : ℝ => (d:ℝ)*z) (integral_congr_ae
    (Eventually.of_forall fun ω => by
      by_cases hh : τ < (x ω).1
      · simp [violationScore,treeRow,upper,hh,sub_pos]
      · simp [hh])))

variable {V : Type} {N : V → Fin d → V} {v : V}
  {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
  {σ : ∀ k, Fin (n k) → Bool} {c : ∀ k, RandomCover N v (G k) (σ k)}
  {l : ℝ}

private theorem fieldMsg_pos {m : ℕ} (G : Graph m) (hl : 0 < l) (s : Fin m → Bool)
    {k : ℕ} (hk : 0 < k) (i : Fin m) : 0 < fieldMsg G s l k i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hlt (u w : Fin m) : graphMsg G s l (j+1) u w < 1 := by
    let a := l*∏ z ∈ univ.filter (G.Adj u),
      (1-(if z = w then 0 else graphMsg G s l j z u))
    change a/(1+a) < 1
    have ha : 0 ≤ a := by
      apply mul_nonneg hl.le (prod_nonneg fun z _ => sub_nonneg.mpr ?_)
      split
      · exact zero_le_one
      · exact (graph_unit hl.le s j z u).2
    exact (div_lt_one (by linarith)).mpr (by linarith)
  let a := l*∏ z ∈ univ.filter (G.Adj i),
    (1-(if z = i then 0 else graphMsg G s l (j+1) z i))
  change 0 < a/(1+a)
  have ha : 0 < a := by
    apply mul_pos hl (prod_pos fun z _ => sub_pos.mpr ?_)
    split
    · exact zero_lt_one
    · exact hlt _ _
  exact div_pos ha (by linarith)

/-- The strict violation event in the Gibbs tail posterior field has
the paper's mass bound. -/
theorem CoverLimit.tail_middle_good (hc : CoverLimit N v c μ id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w)
    (wide : Field.Wide d β) (hl : 0 < l) (hl' : l ≤ 1.05) (hτ : 0 < τ)
    (u : V → (V → Bool) → ℝ) (R : ℕ → ℕ) (hR : ∀ k, 0 < R k)
    (hp : ∀ w, TailPosterior N μ w (u w))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => msgStar N v ω l (R k)) atTop
      (𝓝 (u v ω, fun j => u (N v j) ω)))
    (hno : ∀ᵐ ω ∂μ, Nonatom τ (u v ω, fun j => u (N v j) ω))
    (hpos : ∀ᶠ k in atTop, 0 < n k)
    (hcut : ∀ᶠ k in atTop, CriticalCut 1000 (1/2) d (G k))
    (hclaim : ∀ᶠ k in atTop, Vacancy.Claim d β (n k) (G k)) :
    let S := (d:ℝ)*∫ ω, (if τ < u v ω then (1:ℝ) else 0) ∂μ
    let B := (d:ℝ)*∫ ω, upper τ (u v ω) ∂μ
    let M := (d:ℝ)*∫ ω, lower τ (u v ω) ∂μ
    let R₀ := (d:ℝ)*∫ ω, lowExteriorWeight N v u τ (trunc d β) ω ∂μ
    S < 10*L d → 0.985*L d ≤ B → B ≤ (1+β/5)*L d → M ≤ 2*L d → 0 < R₀ →
    TailExteriorTests N v μ u β l τ (trunc d β) →
    (d:ℝ)*∫ ω, (if τ < u v ω ∧
      tailLowRow N v u τ ω < (1-u v ω)*(M-√(y d β))
      then (1:ℝ) else 0) ∂μ ≤ 2*y d β := by
  intro S B M R₀ hS hB hB' hM hR₀ htest
  let x : (V → Bool) → Star d := fun ω => (u v ω, fun j => u (N v j) ω)
  have hu (w : V) : Measurable (u w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hx : Measurable x := (hu v).prodMk (measurable_pi_lambda _ fun j => hu (N v j))
  have hmap : ∀ᵐ y ∂μ.map x, Nonatom τ y := by
    apply (ae_map_iff hx.aemeasurable ?_).mpr hno
    have he : {y : Star d | Nonatom τ y} =
        {y : Star d | y.1 ≠ τ} ∩ ⋂ j, {y : Star d | y.2 j ≠ τ} := by
      ext y
      simp [Nonatom]
    rw [he]
    exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      (MeasurableSet.iInter fun j =>
        (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const).compl)
  obtain ⟨φ,hφ,happ⟩ := hc.approx rev hl.le R x hx hlim hmap
  have hθ : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hweights (k : ℕ) (i : Fin (n (φ k))) :
      0 < fieldMsg (G (φ k)) (σ (φ k)) l (R k) i ∧
        fieldMsg (G (φ k)) (σ (φ k)) l (R k) i ≤ 0.514 := by
    refine ⟨?_,(Field.msg_theta (G (φ k)) hl.le (σ (φ k)) (R k) i).2.trans hθ⟩
    exact fieldMsg_pos _ hl _ (hR k) i
  have ht : 0 ≤ trunc d β := rpow_nonneg wide.toReady.hp.le _
  have hvac (ω : V → Bool) :
      min (treeRow τ (x ω)).2.2.2.2 (trunc d β) = lowExteriorWeight N v u τ (trunc d β) ω := by
    by_cases hh : τ < u v ω
    · simp [treeRow,x,lowExteriorWeight,hh,min_eq_left ht]
    · simp [treeRow,x,lowExteriorWeight,hh,min_comm]
  have hgo := tail_good_of_approx happ hx wide hτ (hφ.eventually hpos) hweights
    (hφ.eventually hcut) (hφ.eventually hclaim)
  dsimp only at hgo
  simp_rw [hvac] at hgo
  apply hgo hS hB hB' hM hR₀
  refine htest.2.2.trans_eq' (congrArg (fun z : ℝ => (d:ℝ)*z)
    (integral_congr_ae (Eventually.of_forall fun ω => ?_)))
  change |(M/R₀)*lowExteriorWeight N v u τ (trunc d β) ω-lower τ (u v ω)| =
    |M*(lowExteriorWeight N v u τ (trunc d β) ω/R₀)-lower τ (u v ω)|
  congr 1
  ring

end
end Transition.Band

#print axioms Transition.Band.tail_open_violations
#print axioms Transition.Band.tail_good_of_approx
#print axioms Transition.Band.CoverLimit.tail_middle_good
