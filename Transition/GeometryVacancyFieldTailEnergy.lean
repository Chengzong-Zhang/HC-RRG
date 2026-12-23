import Transition.GeometryVacancyFieldTailSupport
import Transition.GeometryVacancyFieldTailDefectMean
import Transition.GeometryVacancyFieldBandCharge

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore
open scoped Topology

variable {V : Type} {d m : ℕ} {N : V → Fin d → V} {v : V}
  {G : Graph m} {σ : Fin m → Bool}
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

def starAggregate (f g : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (x : Star d) : ℝ :=
  Q (f x.1) (∑ j, g (x.2 j))

private theorem RandomCover.aggregate_mean (a : RandomCover N v G σ)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) (l : ℝ) (r : ℕ)
    (f g : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) :
    P8Hardcore.mean (a.freq (supportStar N v r)) (starAggregate f g Q ∘ starFrom N v l r) =
      rateAvg (fun i => Q (f (fieldMsg G σ l r i)) (Field.row G (g ∘ fieldMsg G σ l r) i)) := by
  letI := a.space
  letI := a.prob
  have he (z : Fin m → ℝ) : rateAvg z = ∫ w, z (a.proj w v) ∂a.law := by
    rw [← finite_integral a.law (fun w => a.proj w v) a.measurable z]
    simp only [P8Hardcore.mean,a.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,
      mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [he,finite_integral a.law _ (a.cylinder _)]
  apply integral_congr_ae
  filter_upwards [a.cover] with w hw
  simp only [Function.comp_apply,star_read,starAggregate,msgStar,hw.root rev]
  have hr : Field.row G (g ∘ fieldMsg G σ l r) = rateAdj G (g ∘ fieldMsg G σ l r) := by
    funext i
    simp only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,Field.row,Field.neighbors]
  rw [hr]
  exact congrArg (Q (f (fieldMsg G σ l r (a.proj w v))))
    (hw.sum v (g ∘ fieldMsg G σ l r))

theorem CoverLimit.tail_aggregate_diagonal (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ (f g : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (K : ℝ), 0 ≤ K →
        (∀ z : Star d, |starAggregate f g Q z| ≤ K) →
        (∀ᵐ ω ∂ν, Tendsto (fun r => starAggregate f g Q (msgStar N v ω l (R r)))
          atTop (𝓝 (starAggregate f g Q (x ω)))) →
        Tendsto (fun r => rateAvg (fun i => Q (f (fieldMsg (F (φ r)) (s (φ r)) l (R r) i))
          (Field.row (F (φ r)) (g ∘ fieldMsg (F (φ r)) (s (φ r)) l (R r)) i)))
          atTop (𝓝 (∫ ω, starAggregate f g Q (x ω) ∂ν)) := by
  obtain ⟨φ,hφ,hdiag⟩ := h.tail_star_diagonal (l:=l) (R:=R) (x:=x)
  refine ⟨φ,hφ,?_⟩
  intro f g Q K hK hb hl
  exact (hdiag _ K hK hb hl).congr (fun r => (c (φ r)).aggregate_mean rev l (R r) f g Q)

private theorem mean_mul {n : ℕ} (a : ℝ) (f : Fin n → ℝ) :
    rateAvg (fun i => a*f i) = a*rateAvg f := by unfold rateAvg; rw [← mul_sum,mul_div_assoc]

private theorem mean_add {n : ℕ} (f g : Fin n → ℝ) :
    rateAvg (fun i => f i+g i) = rateAvg f+rateAvg g := by unfold rateAvg; rw [sum_add_distrib,add_div]

private theorem mass_as_mean {n d : ℕ} (f : Fin n → ℝ) :
    (∑ i, f i)/Transition.N n d = (d:ℝ)*rateAvg f := by
  unfold Transition.N rateAvg
  rw [div_div_eq_mul_div,mul_comm,mul_div_assoc]

set_option maxHeartbeats 800000 in
/-- The finite level-set estimate passes to the same star on which the
defect and radial prices are defined. -/
theorem CoverLimit.tail_centered_error (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l γ K : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (hL : 0 ≤ L d) (hγ : 0 < γ) (hγ' : γ < 1)
    (hK : 0 ≤ K) (hc : ∀ᶠ k in atTop, CriticalCut 1000 γ d (F k))
    (a w : ℝ → ℝ) (hw : ∀ p, 0 ≤ w p ∧ w p ≤ K) (ha : ∀ p, |a p| ≤ 2*w p)
    (hlim : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      let q := fun k => coord (msgStar N v ω l (R k)) i
      let p := coord (x ω) i
      Tendsto (a ∘ q) atTop (𝓝 (a p)) ∧ Tendsto (w ∘ q) atTop (𝓝 (w p)) ∧
        Tendsto (fun k => (a (q k))^2/w (q k)) atTop (𝓝 ((a p)^2/w p))) :
    let r := fun ω => a (x ω).1
    let Ar := fun ω => ∑ j, a ((x ω).2 j)
    let Aw := fun ω => ∑ j, w ((x ω).2 j)
    let W := (d:ℝ)*(∫ ω, w (x ω).1 ∂ν)
    let e := fun ω => (r ω)^2/w (x ω).1
    let E := ∫ ω, e ω ∂ν
    Neg.neg (∫ ω, r ω*Ar ω ∂ν) ≤
      15*(γ*W+2000*L d*γ⁻¹*K/(γ*γ))*E +
        2*γ*((∫ ω, e ω*Aw ω ∂ν)+W*E) := by
  intro r Ar Aw W e E
  obtain ⟨φ,hφ,hdiag⟩ := h.tail_aggregate_diagonal rev (l:=l) (R:=R) (x:=x)
  let p := fun k => fieldMsg (F (φ k)) (s (φ k)) l (R k)
  let u := fun k => a ∘ p k
  let b := fun k => w ∘ p k
  let q := fun t => (a t)^2/w t
  let Q := fun k => q ∘ p k
  have hc₀ (k : ℕ) : Field.Control (u k) (b k) K := ⟨fun i => hw _,fun i => ha _⟩
  have hab (t : ℝ) : |a t| ≤ 2*K := (ha t).trans (mul_le_mul_of_nonneg_left (hw t).2 (by norm_num))
  have hwb (t : ℝ) : |w t| ≤ K := by rw [abs_of_nonneg (hw t).1]; exact (hw t).2
  have hqb (t : ℝ) : |q t| ≤ 4*K := by
    change |(a t)^2/w t| ≤ 4*K
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hw t).1)]
    rcases (hw t).1.eq_or_lt with h₀|h₀
    · rw [← h₀,div_zero]
      positivity
    · apply (div_le_iff₀ h₀).mpr
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) (ha t) 2
      rw [sq_abs] at h₁
      exact h₁.trans (by nlinarith only [(hw t).2,
        mul_le_mul_of_nonneg_left (hw t).2 (hw t).1])
  have single (f : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ p, |f p| ≤ B)
      (ht : ∀ᵐ ω ∂ν, Tendsto (fun r => f (msgStar N v ω l (R r)).1) atTop (𝓝 (f (x ω).1))) :
      Tendsto (fun k => rateAvg (f ∘ p k)) atTop (𝓝 (∫ ω, f (x ω).1 ∂ν)) :=
    hdiag f (fun _ => 0) (fun z _ => z) B hB (fun t => hf _) ht
  have pair (f g : ℝ → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
      (hf : ∀ p, |f p| ≤ B) (hg : ∀ p, |g p| ≤ C)
      (ht : ∀ᵐ ω ∂ν,
        Tendsto (fun r => f (msgStar N v ω l (R r)).1) atTop (𝓝 (f (x ω).1)) ∧
        ∀ j, Tendsto (fun r => g ((msgStar N v ω l (R r)).2 j)) atTop (𝓝 (g ((x ω).2 j)))) :
      Tendsto (fun k => rateAvg (fun i => f (p k i)*Field.row (F (φ k)) (g ∘ p k) i))
        atTop (𝓝 (∫ ω, f (x ω).1*(∑ j, g ((x ω).2 j)) ∂ν)) := by
    refine hdiag f g (· * ·) (B*((d:ℝ)*C)) (by positivity) (fun t => ?_) ?_
    · unfold starAggregate
      rw [abs_mul]
      refine mul_le_mul (hf _) ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) hB
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => hg (t.2 j)))
    · filter_upwards [ht] with ω hω
      exact hω.1.mul (tendsto_finset_sum _ fun j _ => hω.2 j)
  have hW := (single w hK hwb (hlim.mono fun ω hω => (hω none).2.1)).const_mul (d:ℝ)
  have hE := single q (show 0 ≤ 4*K by positivity) hqb (hlim.mono fun ω hω => (hω none).2.2)
  have hA := pair a a (show 0 ≤ 2*K by positivity) (show 0 ≤ 2*K by positivity)
    hab hab (hlim.mono fun ω hω => ⟨(hω none).1,fun j => (hω (some j)).1⟩)
  have hF := pair q w (show 0 ≤ 4*K by positivity) hK
    hqb hwb (hlim.mono fun ω hω => ⟨(hω none).2.2,fun j => (hω (some j)).2.1⟩)
  let D := 2000*L d*γ⁻¹*K/(γ*γ)
  have hfin : ∀ᶠ k in atTop,
      -(rateAvg (fun i => u k i*Field.row (F (φ k)) (u k) i)) ≤
        15*(γ*((d:ℝ)*rateAvg (b k))+D)*rateAvg (Q k) +
        2*γ*(rateAvg (fun i => Q k i*Field.row (F (φ k)) (b k) i)+
          ((d:ℝ)*rateAvg (b k))*rateAvg (Q k)) := by
    filter_upwards [hφ.eventually hc] with k hk
    have hs := Field.centered_error hL hK hγ hγ' hk (hc₀ k)
    have hne : 0 ≤ (n (φ k):ℝ) := Nat.cast_nonneg _
    have hs' := div_le_div_of_nonneg_right hs hne
    rw [neg_div] at hs'
    change -(rateAvg (fun i => u k i*Field.row (F (φ k)) (u k) i)) ≤ _ at hs'
    apply hs'.trans_eq
    rw [add_div,mul_div_assoc,mul_div_assoc]
    change 15*Field.fee d γ K (b k)*rateAvg (Q k) +
      2*rateAvg (Field.farFee d (F (φ k)) γ (u k) (b k)) = _
    have hfee : Field.fee d γ K (b k) = γ*((d:ℝ)*rateAvg (b k))+D := by
      rw [Field.fee,mul_div_assoc,mass_as_mean]
    have hfar : rateAvg (Field.farFee d (F (φ k)) γ (u k) (b k)) =
        γ*(rateAvg (fun i => Q k i*Field.row (F (φ k)) (b k) i)+
          ((d:ℝ)*rateAvg (b k))*rateAvg (Q k)) := by
      unfold Field.farFee
      rw [mass_as_mean]
      simp_rw [show ∀ i, Field.price (u k) (b k) i = Q k i from fun _ => rfl]
      have he : (fun i => γ*Q k i*(Field.row (F (φ k)) (b k) i+((d:ℝ)*rateAvg (b k)))) =
          (fun i => γ*(Q k i*Field.row (F (φ k)) (b k) i+((d:ℝ)*rateAvg (b k))*Q k i)) := by
        funext i
        ring
      rw [he,mean_mul,mean_add,mean_mul]
    rw [hfee,hfar]
    ring
  have hfLim := (((hW.const_mul γ).add_const D).const_mul (15:ℝ)).mul hE
  have hgLim := (hF.add (hW.mul hE)).const_mul (2*γ)
  exact le_of_tendsto_of_tendsto hA.neg (hfLim.add hgLim) hfin

/-- Paper weight for the low occupation residual. -/
def lowWeight (q τ p : ℝ) : ℝ := if τ < p then 0 else p+q

theorem lowWeight_control {q τ δ : ℝ} (hq : 0 < q) (hqt : q ≤ τ)
    (ht : τ ≤ δ) (hδ : δ ≤ 0.01) {z : ℝ} (hz : 0 ≤ z) :
    (0 ≤ lowWeight q τ z ∧ lowWeight q τ z ≤ 2*δ) ∧
      |lowResidual q τ z| ≤ 2*lowWeight q τ z := by
  have hq' : q ≤ 0.01 := hqt.trans (ht.trans hδ)
  by_cases hh : τ < z
  · have hd : 0 ≤ δ := hq.le.trans (hqt.trans ht)
    simp [lowWeight,lowResidual,hh,hd]
  have hbelow : z ≤ δ := (le_of_not_gt hh).trans ht
  simp only [lowWeight,lowResidual,if_neg hh]
  refine ⟨⟨by positivity,by linarith only [hbelow,hqt,ht]⟩,?_⟩
  rcases le_total q z with h|h
  · obtain ⟨h₁,h₂⟩ := Field.phi_close hq.le hq' hq.le h (hbelow.trans hδ)
    rw [abs_of_nonneg ((sub_nonneg.mpr h).trans h₁)]
    linarith only [h₂,hq.le]
  · obtain ⟨h₁,h₂⟩ := Field.phi_close hq.le hq' hz h hq'
    rw [abs_of_nonpos (by linarith only [sub_nonneg.mpr h,h₁])]
    linarith only [h₂,hz]

theorem lowWeight_tendsto {q τ z : ℝ} {f : ℕ → ℝ} (hq : 0 < q)
    (hqt : q ≤ τ) (ht : τ ≤ 0.01) (hz : 0 ≤ z) (hneq : z ≠ τ)
    (h : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun k => lowResidual q τ (max 0 (f k))) atTop (𝓝 (lowResidual q τ z)) ∧
    Tendsto (fun k => lowWeight q τ (max 0 (f k))) atTop (𝓝 (lowWeight q τ z)) ∧
    Tendsto (fun k => (lowResidual q τ (max 0 (f k)))^2/lowWeight q τ (max 0 (f k)))
      atTop (𝓝 ((lowResidual q τ z)^2/lowWeight q τ z)) := by
  have hzτ : 0 < τ := hq.trans_le hqt
  have hm : Tendsto (fun k => max 0 (f k)) atTop (𝓝 z) := by
    have hc : Continuous (fun z : ℝ => max 0 z) := continuous_const.max continuous_id
    have hm := (hc.tendsto z).comp h
    simpa only [Function.comp_apply,id_eq,max_eq_right hz] using hm
  rcases lt_or_gt_of_ne hneq with hl|hl
  · have he := hm.eventually (gt_mem_nhds hl)
    have h₀ : 0 < 1-z/(1-q) :=
      sub_pos.mpr ((div_lt_one (by linarith [hqt.trans ht])).mpr (by linarith))
    have h₁ : Tendsto (fun k => Field.phi q (max 0 (f k))-Field.phi q q) atTop
        (𝓝 (Field.phi q z-Field.phi q q)) :=
      ((((tendsto_const_nhds (x:=(1:ℝ))).sub (hm.div_const (1-q))).log h₀.ne').neg).sub_const _
    have h₂ := hm.add_const q
    have h₃ := (h₁.pow 2).div h₂ (show z+q ≠ 0 by positivity)
    simp only [lowWeight,lowResidual,if_neg (not_lt_of_ge hl.le)]
    refine ⟨h₁.congr' ?_,h₂.congr' ?_,h₃.congr' ?_⟩
    all_goals
      filter_upwards [he] with k hk
      simp only [lowWeight,lowResidual,if_neg (not_lt_of_ge hk.le),Pi.div_apply]
  · have he := hm.eventually (lt_mem_nhds hl)
    simp only [lowWeight,lowResidual,if_pos hl,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    repeat' constructor
    all_goals
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with k hk
      simp only [lowWeight,lowResidual,if_pos hk,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]

set_option maxHeartbeats 600000 in
/-- The near/far centered-form estimate for the actual paper residual. -/
theorem CoverLimit.tail_residual_centered (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l β q τ : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (wide : Field.Wide d β) (hl : 0 < l)
    (hq : 0 < q) (hqt : q ≤ τ) (ht : τ ≤ power d (-β))
    (hc : ∀ᶠ k in atTop, CriticalCut 1000 (Field.gamma d β) d (F k))
    (ha : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hno : ∀ᵐ ω ∂ν, Nonatom τ (x ω))
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω))) :
    let r := fun ω => lowResidual q τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
    let Aw := fun ω => ∑ j, lowWeight q τ ((x ω).2 j)
    let W := (d:ℝ)*(∫ ω, lowWeight q τ (x ω).1 ∂ν)
    let e := fun ω => (r ω)^2/lowWeight q τ (x ω).1
    let E := ∫ ω, e ω ∂ν
    let γ := Field.gamma d β
    Neg.neg (∫ ω, r ω*Ar ω ∂ν) ≤
      15*(γ*W+2000*L d*γ⁻¹*(2*power d (-β))/(γ*γ))*E +
        2*γ*((∫ ω, e ω*Aw ω ∂ν)+W*E) := by
  intro r Ar Aw W e E γ
  let a (z : ℝ) := lowResidual q τ (max 0 z)
  let w (z : ℝ) := lowWeight q τ (max 0 z)
  have hd : power d (-β) ≤ 0.01 := by
    have hh : power d (-β) ≤ Vacancy.tiny d β :=
      rpow_le_rpow_of_exponent_le wide.toReady.one (by linarith [wide.toReady.pos])
    linarith only [hh,wide.toReady.negligible]
  have hcontrols (z : ℝ) := lowWeight_control hq hqt ht hd (z:=max 0 z) (le_max_left _ _)
  have hcv : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      0 ≤ coord (x ω) i ∧ coord (x ω) i ≠ τ ∧
      Tendsto (fun k => coord (msgStar N v ω l (R k)) i) atTop (𝓝 (coord (x ω) i)) := by
    filter_upwards [ha,hno,hlim] with ω hae hne hw
    have he := hae.equation hl
    intro i
    cases i with
    | none => exact ⟨he.1.le,hne.1,hw.fst_nhds⟩
    | some j => exact ⟨(he.2.2.1 j).1.le,hne.2 j,(tendsto_pi_nhds.mp hw.snd_nhds) j⟩
  have hlim' : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      let f := fun k => coord (msgStar N v ω l (R k)) i
      let z := coord (x ω) i
      Tendsto (a ∘ f) atTop (𝓝 (a z)) ∧ Tendsto (w ∘ f) atTop (𝓝 (w z)) ∧
        Tendsto (fun k => (a (f k))^2/w (f k)) atTop (𝓝 ((a z)^2/w z)) := by
    filter_upwards [hcv] with ω hω i
    obtain ⟨h₀,h₁,h₂⟩ := hω i
    simpa only [a,w,max_eq_right h₀,Function.comp_apply] using
      (lowWeight_tendsto hq hqt (ht.trans hd) h₀ h₁ h₂)
  have hh := h.tail_centered_error rev (l:=l) (R:=R) (x:=x) (by linarith [wide.hL])
    (Field.gamma_small wide).1 (Field.gamma_small wide).2.1 (K:=2*power d (-β))
    (by unfold power; positivity) hc a w (fun z => (hcontrols z).1) (fun z => (hcontrols z).2)
    hlim'
  have heq : ∀ᵐ ω ∂ν, a (x ω).1 = r ω ∧ w (x ω).1 = lowWeight q τ (x ω).1 ∧
      (∑ j, a ((x ω).2 j)) = Ar ω ∧ (∑ j, w ((x ω).2 j)) = Aw ω := by
    filter_upwards [hcv] with ω hω
    have hr : 0 ≤ (x ω).1 := (hω none).1
    have hj (j : Fin d) : 0 ≤ (x ω).2 j := (hω (some j)).1
    simp [a,w,r,Ar,Aw,max_eq_right hr,max_eq_right (hj _)]
  dsimp only at hh
  have hAeq : (∫ ω, a (x ω).1*(∑ j, a ((x ω).2 j)) ∂ν) = ∫ ω, r ω*Ar ω ∂ν :=
    integral_congr_ae (heq.mono fun ω h => by
      change a (x ω).1*(∑ j, a ((x ω).2 j)) = r ω*Ar ω
      rw [h.1,h.2.2.1])
  have hWeq : (∫ ω, w (x ω).1 ∂ν) = ∫ ω, lowWeight q τ (x ω).1 ∂ν :=
    integral_congr_ae (heq.mono fun _ h => h.2.1)
  have hEeq : (∫ ω, (a (x ω).1)^2/w (x ω).1 ∂ν) = ∫ ω, e ω ∂ν :=
    integral_congr_ae (heq.mono fun ω h => by simp only [h.1,h.2.1,e])
  have hFeq : (∫ ω, (a (x ω).1)^2/w (x ω).1*(∑ j, w ((x ω).2 j)) ∂ν) =
      ∫ ω, e ω*Aw ω ∂ν :=
    integral_congr_ae (heq.mono fun ω h => by simp only [h.1,h.2.1,h.2.2.2,e])
  rw [hAeq,hWeq,hEeq,hFeq] at hh
  exact hh

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_centered_error
#print axioms Transition.Band.CoverLimit.tail_residual_centered
