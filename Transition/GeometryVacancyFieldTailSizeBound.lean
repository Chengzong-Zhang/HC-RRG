import Transition.GeometryVacancyFieldTailStationary
import Transition.GeometryLemma

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore
open scoped Topology

variable {V : Type} {d n : ℕ} {N : V → Fin d → V} {v : V}
  {G : Graph n} {s : Fin n → Bool}
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {σ : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (σ k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

def starCount {d : ℕ} (f : ℝ → ℝ) (x : Star d) : ℝ := f x.1
def starCut {d : ℕ} (f g : ℝ → ℝ) (x : Star d) : ℝ := f x.1 * (∑ j, g (x.2 j))

private theorem RandomCover.starCount_mean (a : RandomCover N v G s)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (l : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    P8Hardcore.mean (a.freq (supportStar N v k)) (starCount f ∘ starFrom N v l k) =
      rateAvg (f ∘ fieldMsg G s l k) := by
  letI := a.space
  letI := a.prob
  have he (g : Fin n → ℝ) : rateAvg g = ∫ w, g (a.proj w v) ∂a.law := by
    rw [← finite_integral a.law (fun w => a.proj w v) a.measurable g]
    simp only [P8Hardcore.mean,a.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [he,finite_integral a.law _ (a.cylinder _)]
  apply integral_congr_ae
  filter_upwards [a.cover] with w hw
  simp only [Function.comp_apply,star_read,starCount,msgStar,hw.root rev]

private theorem RandomCover.starCut_mean (a : RandomCover N v G s)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (l : ℝ) (k : ℕ) (f g : ℝ → ℝ) :
    P8Hardcore.mean (a.freq (supportStar N v k)) (starCut f g ∘ starFrom N v l k) =
      rateAvg (fun i => f (fieldMsg G s l k i)*rateAdj G (g ∘ fieldMsg G s l k) i) := by
  letI := a.space
  letI := a.prob
  have he (h : Fin n → ℝ) : rateAvg h = ∫ w, h (a.proj w v) ∂a.law := by
    rw [← finite_integral a.law (fun w => a.proj w v) a.measurable h]
    simp only [P8Hardcore.mean,a.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [he,finite_integral a.law _ (a.cylinder _)]
  apply integral_congr_ae
  filter_upwards [a.cover] with w hw
  simp only [Function.comp_apply,star_read,starCut,msgStar,hw.root rev]
  exact congrArg (fun z => f (fieldMsg G s l k (a.proj w v))*z)
    (hw.sum v (g ∘ fieldMsg G s l k))

/-- A fixed diagonal works simultaneously for the one-site and ordered
adjacent-pair tail statistics. The test only has to converge almost surely,
so threshold indicators can be used at nonatoms. -/
theorem CoverLimit.tail_star_diagonal (h : CoverLimit N v c ν id)
    {l : ℝ} {R : ℕ → ℕ} {x : (V → Bool) → Star d} :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ (f : Star d → ℝ) (C : ℝ), 0 ≤ C → (∀ y, |f y| ≤ C) →
      (∀ᵐ ω ∂ν, Tendsto (fun r => f (msgStar N v ω l (R r))) atTop (𝓝 (f (x ω)))) →
      Tendsto (fun r => P8Hardcore.mean ((c (φ r)).freq (supportStar N v (R r)))
        (f ∘ starFrom N v l (R r))) atTop (𝓝 (∫ ω, f (x ω) ∂ν)) := by
  let S := fun r => supportStar N v (R r)
  let A := fun r ω => readSpin (S r) ω
  have hp (r : ℕ) : Tendsto (fun k => (c k).freq (S r)) atTop
      (𝓝 (fun y => (ν {ω | A r ω = y}).toReal)) := h.converges (S r)
  obtain ⟨φ,hφ,hdiag⟩ := diagonal_frequency hp
  refine ⟨φ,hφ,?_⟩
  intro f C hC hf hl
  let g := fun r => f ∘ starFrom N v l (R r)
  have hm (r : ℕ) : Measurable (fun ω => g r (A r ω)) := by
    intro u _
    have he : (fun ω => g r (A r ω)) ⁻¹' u =
        ⋃ i, if g r i ∈ u then {ω | A r ω = i} else ∅ := by
      ext ω
      rw [Set.mem_preimage,Set.mem_iUnion]
      constructor
      · intro hω
        exact ⟨A r ω,by rw [if_pos (show g r (A r ω) ∈ u from hω)]; exact rfl⟩
      · rintro ⟨i,hi⟩
        split at hi
        · change A r ω = i at hi
          subst i
          assumption
        · exact False.elim hi
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    split
    · exact h.measurable (S r) i
    · exact MeasurableSet.empty
  have hd : Tendsto (fun r => ∫ ω, g r (A r ω) ∂ν)
      atTop (𝓝 (∫ ω, f (x ω) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun r => (hm r).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro r
      exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf _
    · filter_upwards [hl] with ω hω
      simpa only [g,A,S,Function.comp_apply,star_read] using hω
  have hsum := (hdiag g C hC (fun r y => hf _)).add hd
  rw [zero_add] at hsum
  apply hsum.congr
  intro r
  rw [finite_integral ν (A r) (h.measurable (S r)),sub_add_cancel]

def tailIndicator (A : ℝ → Prop) (u : ℝ) : ℝ := if A u then 1 else 0

private theorem tailIndicator_unit (A : ℝ → Prop) (u : ℝ) :
    0 ≤ tailIndicator A u ∧ tailIndicator A u ≤ 1 := by
  unfold tailIndicator
  split <;> norm_num

/-- In the actual Gibbs tail, a vertex above τ has at most
log(l/τ)/α neighbors whose posterior occupation exceeds α. -/
theorem Aligned.posterior_high_degree {l α τ : ℝ} {x : Star d}
    (h : Aligned l x) (hl : 0 < l) (ha : 0 < α) (hτ : 0 < τ) (hx : τ ≤ x.1) :
    (∑ j, tailIndicator (fun y => α < y) (x.2 j)) ≤ log (l/τ)/α := by
  obtain ⟨hp,hp',hn,he⟩ := h.equation hl
  have hθ : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr : 0 < 1-x.1 := sub_pos.mpr (hp'.trans_lt hθ)
  have hsum : α*(∑ j, tailIndicator (fun y => α < y) (x.2 j)) ≤
      ∑ j, Field.phi x.1 (x.2 j) := by
    rw [mul_sum]
    refine sum_le_sum (fun j _ => ?_)
    have hphi := Field.phi_lower hp.le (hn j).1.le (hn j).2.2
    by_cases hj : α < x.2 j
    · simpa only [tailIndicator,if_pos hj,mul_one] using hj.le.trans hphi
    · simpa only [tailIndicator,if_neg hj,mul_zero] using (hn j).1.le.trans hphi
  have hz : Field.z l x.1 ≤ log (l/τ) := by
    unfold Field.z
    refine log_le_log (by positivity) ?_
    exact (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hl.le (by linarith : 1-x.1 ≤ 1)) hp.le).trans
      (div_le_div_of_nonneg_left hl.le hτ hx)
  rw [← he] at hsum
  exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hsum.trans hz)

private theorem rateAvg_indicator {A : ℝ → Prop} (p : Fin n → ℝ) :
    rateAvg (tailIndicator A ∘ p) =
      ((univ.filter fun i => A (p i)).card:ℝ)/n := by
  unfold rateAvg
  rw [← sum_boole]
  rfl

private theorem rateAvg_cutIndicator {A B : ℝ → Prop} (p : Fin n → ℝ) :
    rateAvg (fun i => tailIndicator A (p i)*rateAdj G (tailIndicator B ∘ p) i) =
      cutCount G (univ.filter fun i => A (p i)) (univ.filter fun i => B (p i))/n := by
  unfold rateAvg rateAdj cutCount
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : A (p i)
  · simp only [tailIndicator,hi,if_true,one_mul,Function.comp_apply,sum_filter]
    exact sum_congr rfl fun j _ => by by_cases hj : B (p j) <;> simp [hj]
  · simp [tailIndicator,hi]

/-- The §6 joint size bound on the empirical limiting star with strict
size and cross-edge margins. The internal ordered edge coefficient is exact. -/
theorem CoverLimit.tail_joint_of_margins (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    {κ b l : ℝ} (hd : 0 < d) (hb : Scale d b)
    (hjoint : ∀ᶠ k in atTop, JointProperty d κ (m k) (F k))
    {R : ℕ → ℕ} {x : (V → Bool) → Star d}
    (A B : ℝ → Prop) (hdis : ∀ u, A u → ¬ B u)
    (hA : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => tailIndicator A (coord (msgStar N v ω l (R r)) i)) atTop
        (𝓝 (tailIndicator A (coord (x ω) i))))
    (hB : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => tailIndicator B (coord (msgStar N v ω l (R r)) i)) atTop
        (𝓝 (tailIndicator B (coord (x ω) i)))) :
    let a := (d:ℝ)*(∫ ω, starCount (tailIndicator A) (x ω) ∂ν)
    let u := (d:ℝ)*(∫ ω, starCount (tailIndicator B) (x ω) ∂ν)
    let t := (d:ℝ)*(∫ ω, starCut (tailIndicator A) (tailIndicator A) (x ω) ∂ν)/2
    let e := (d:ℝ)*(∫ ω, starCut (tailIndicator A) (tailIndicator B) (x ω) ∂ν)
    1.9*L d < a → a < 2.02*L d → (u = 0 ∨ e < 0.001*L d*u) →
    a+u/2 ≤ b+2*κ*t+power d (-κ/3) := by
  intro a u t e ha₀ ha₁ he
  obtain ⟨φ,hφ,hmean⟩ := h.tail_star_diagonal (l:=l) (R:=R) (x:=x)
  let p := fun k => fieldMsg (F (φ k)) (σ (φ k)) l (R k)
  let S := fun k => univ.filter (fun i => A (p k i))
  let T := fun k => univ.filter (fun i => B (p k i))
  have hS (k : ℕ) : Disjoint (S k) (T k) := Finset.disjoint_left.mpr
    (fun j hj hj' => hdis _ (mem_filter.mp hj).2 (mem_filter.mp hj').2)
  have hcount (U : ℝ → Prop)
      (hU : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
        Tendsto (fun r => tailIndicator U (coord (msgStar N v ω l (R r)) i)) atTop
          (𝓝 (tailIndicator U (coord (x ω) i)))) :
      Tendsto (fun k => ((univ.filter (fun i => U (p k i))).card:ℝ)/Transition.N (m (φ k)) d)
        atTop (𝓝 ((d:ℝ)*(∫ ω, starCount (tailIndicator U) (x ω) ∂ν))) := by
    have hc := hmean (starCount (tailIndicator U)) 1 zero_le_one
      (fun z => by
        unfold starCount
        rw [abs_of_nonneg (tailIndicator_unit U _).1]
        exact (tailIndicator_unit U _).2)
      (hU.mono fun _ hw => hw none)
    apply (hc.const_mul (d:ℝ)).congr
    intro k
    rw [RandomCover.starCount_mean (c (φ k)) rev l (R k), rateAvg_indicator]
    unfold p Transition.N
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    ring
  have hcut (U W : ℝ → Prop)
      (hU : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
        Tendsto (fun r => tailIndicator U (coord (msgStar N v ω l (R r)) i)) atTop
          (𝓝 (tailIndicator U (coord (x ω) i))))
      (hW : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
        Tendsto (fun r => tailIndicator W (coord (msgStar N v ω l (R r)) i)) atTop
          (𝓝 (tailIndicator W (coord (x ω) i)))) :
      Tendsto (fun k => cutCount (F (φ k)) (univ.filter (fun i => U (p k i)))
        (univ.filter (fun i => W (p k i)))/Transition.N (m (φ k)) d)
        atTop (𝓝 ((d:ℝ)*(∫ ω, starCut (tailIndicator U) (tailIndicator W) (x ω) ∂ν))) := by
    have hc := hmean (starCut (tailIndicator U) (tailIndicator W)) (d:ℝ) (by positivity)
      (fun z => by
        unfold starCut
        have h₀ : 0 ≤ ∑ j, tailIndicator W (z.2 j) :=
          sum_nonneg (fun j _ => (tailIndicator_unit W _).1)
        have h₁ : ∑ j, tailIndicator W (z.2 j) ≤ d := by
          simpa using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (tailIndicator_unit W (z.2 j)).2)
        rw [abs_of_nonneg (mul_nonneg (tailIndicator_unit U _).1 h₀)]
        exact (mul_le_of_le_one_left h₀ (tailIndicator_unit U _).2).trans h₁)
      (by
        filter_upwards [hU,hW] with _ hw hw'
        exact (hw none).mul (tendsto_finset_sum univ fun j _ => hw' (some j)))
    apply (hc.const_mul (d:ℝ)).congr
    intro k
    rw [RandomCover.starCut_mean (c (φ k)) rev l (R k), rateAvg_cutIndicator]
    unfold p Transition.N
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    ring
  have hhS : Tendsto (fun k => ((S k).card:ℝ)/Transition.N (m (φ k)) d) atTop (𝓝 a) :=
    hcount A hA
  have hhT : Tendsto (fun k => ((T k).card:ℝ)/Transition.N (m (φ k)) d) atTop (𝓝 u) :=
    hcount B hB
  have hhE : Tendsto (fun k => cutCount (F (φ k)) (S k) (T k)/Transition.N (m (φ k)) d)
      atTop (𝓝 e) := hcut A B hA hB
  have hhI : Tendsto (fun k => cutCount (F (φ k)) (S k) (S k)/(2*Transition.N (m (φ k)) d))
      atTop (𝓝 t) := by
    refine ((hcut A A hA hA).div_const 2).congr (fun k => ?_)
    change (cutCount (F (φ k)) (S k) (S k)/Transition.N (m (φ k)) d)/2 =
      cutCount (F (φ k)) (S k) (S k)/(2*Transition.N (m (φ k)) d)
    rw [div_div,mul_comm (Transition.N (m (φ k)) d) 2]
  have glue (U : ∀ k, Finset (Fin (m (φ k))))
      (hU : Tendsto (fun k => ((U k).card:ℝ)/Transition.N (m (φ k)) d) atTop (𝓝 u))
      (hSU : ∀ k, Disjoint (S k) (U k))
      (hX : ∀ᶠ k in atTop, cutCount (F (φ k)) (S k) (U k) ≤ 0.001*L d*(U k).card) :
      a+u/2 ≤ b+2*κ*t+power d (-κ/3) := by
    have hfin : ∀ᶠ k in atTop,
      (S k).card/Transition.N (m (φ k)) d+((U k).card/Transition.N (m (φ k)) d)/2 ≤
      b+2*κ*(cutCount (F (φ k)) (S k) (S k)/(2*Transition.N (m (φ k)) d))+power d (-κ/3) := by
      filter_upwards [hφ.eventually hjoint,hhS.eventually (lt_mem_nhds ha₀),
        hhS.eventually (gt_mem_nhds ha₁),hX] with k hJ hlo hhi hx
      exact hJ b hb _ _ (hSU k) hlo.le hhi.le hx
    exact le_of_tendsto_of_tendsto (hhS.add (hU.div_const 2))
      (((hhI.const_mul (2*κ)).const_add b).add_const _) hfin
  rcases he with hz|hh
  · apply glue (fun _ => ∅)
    · simpa only [card_empty,Nat.cast_zero,zero_div,hz] using
        (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    · simp
    · exact Eventually.of_forall (fun k => by simp [cutCount])
  · apply glue T hhT hS
    filter_upwards [hφ.eventually hpos,hhE.eventually_lt (hhT.const_mul (0.001*L d)) hh] with k hk hx
    have hN : 0 < Transition.N (m (φ k)) d := by unfold Transition.N; positivity
    have hcross : cutCount (F (φ k)) (S k) (T k) ≤ 0.001*L d*(T k).card := by
      apply (div_le_div_iff_of_pos_right hN).mp
      rw [mul_div_assoc]
      exact hx.le
    exact hcross

private theorem threshold_eventually {z : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto z atTop (𝓝 b)) (hn : b ≠ a) :
    ∀ᶠ k in atTop, (a < z k) ↔ a < b := by
  rcases lt_or_gt_of_ne hn with hl | hu
  · filter_upwards [h.eventually (gt_mem_nhds hl)] with k hk
    simp [not_lt_of_ge hk.le,not_lt_of_ge hl.le]
  · filter_upwards [h.eventually (lt_mem_nhds hu)] with k hk
    simp [hk,hu]

/-- Once the two thresholds and the numerical margins are fixed, the joint
profile estimate holds for the actual tail posterior and its adjacent sites.
Nonatoms are expressed by almost sure avoidance at the finitely many
coordinates of the star. -/
theorem GibbsBalls.posterior_joint_size_of_margins {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
    (h : GibbsBalls a ν l hl)
    (hc : CoverLimit N v c ν id) (hpos : ∀ᶠ k in atTop, 0 < m k)
    {κ b : ℝ} (hd : 0 < d) (hp : 0 < l) (hb : Scale d b)
    (hjoint : ∀ᶠ k in atTop, JointProperty d κ (m k) (F k))
    (α τ : ℝ) :
    ∃ x : (V → Bool) → Star d, (∀ i : Option (Fin d),
      TailPosterior N ν (site N v i) (fun ω => coord (x ω) i)) ∧
      ((∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (x ω) i ≠ α ∧ coord (x ω) i ≠ τ) →
        let A := tailIndicator (fun z => α < z)
        let B := tailIndicator (fun z => τ < z ∧ z ≤ α)
        let r := (d:ℝ)*(∫ ω, starCount A (x ω) ∂ν)
        let u := (d:ℝ)*(∫ ω, starCount B (x ω) ∂ν)
        let t := (d:ℝ)*(∫ ω, starCut A A (x ω) ∂ν)/2
        let e := (d:ℝ)*(∫ ω, starCut A B (x ω) ∂ν)
        1.9*L d < r → r < 2.02*L d → (u = 0 ∨ e < 0.001*L d*u) →
        r+u/2 ≤ b+2*κ*t+power d (-κ/3)) := by
  let g := h.balls v
  obtain ⟨x,φ,_,hφ,ht⟩ := g.shell.subsequence
  let y := posteriorStar N v l φ
  have hu (i : Option (Fin d)) := h.tail_coord v i hφ (ht.mono fun _ hw => hw.1)
  have he : ∀ᵐ ω ∂ν, y ω = x ω := by
    filter_upwards [ae_all_iff.mpr (fun i => (hu i).2)] with ω hw
    exact Prod.ext (hw none) (funext fun j => hw (some j))
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (y ω)) := by
    filter_upwards [he,ht] with ω hω hw
    rw [hω]
    exact hw.1.congr (fun k => h.field v (φ k) ω)
  refine ⟨y,?_,?_⟩
  · intro i
    cases i with
    | none => exact (hu none).1
    | some j => exact (hu (some j)).1
  intro hn
  have hy : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun k => coord (msgStar N v ω l (2*φ k+2)) i) atTop (𝓝 (coord (y ω) i)) := by
    filter_upwards [hlim] with ω hw
    intro i
    cases i with
    | none => exact (continuous_fst.tendsto _).comp hw
    | some j => exact ((continuous_apply j).comp continuous_snd |>.tendsto _).comp hw
  apply hc.tail_joint_of_margins a.rev hpos (l:=l) (x:=y) hd hb hjoint (R:=fun k => 2*φ k+2)
    (A:=fun u => α < u) (B:=fun u => τ < u ∧ u ≤ α)
    (fun _ hw hw' => (not_lt_of_ge hw'.2) hw)
  · filter_upwards [hy,hn] with ω hw hω
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [threshold_eventually (hw i) (hω i).1] with k hk
    simp only [tailIndicator,hk]
  · filter_upwards [hy,hn] with ω hw hω
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [threshold_eventually (hw i) (hω i).1,
      threshold_eventually (hw i) (hω i).2] with k hk hk'
    simp only [tailIndicator,← not_lt,hk,hk']

private def starGood {d : ℕ} (A : ℝ → Prop) (K : ℝ) (x : Star d) : ℝ :=
  if A x.1 ∧ (∑ j, tailIndicator A (x.2 j)) ≤ K then 1 else 0

private theorem RandomCover.starGood_mean (a : RandomCover N v G s)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (l : ℝ) (k : ℕ) (A : ℝ → Prop) (K : ℝ) :
    P8Hardcore.mean (a.freq (supportStar N v k)) (starGood A K ∘ starFrom N v l k) =
      rateAvg (fun i =>
        if A (fieldMsg G s l k i) ∧ rateAdj G (tailIndicator A ∘ fieldMsg G s l k) i ≤ K
        then 1 else 0) := by
  letI := a.space
  letI := a.prob
  have he (f : Fin n → ℝ) : rateAvg f = ∫ w, f (a.proj w v) ∂a.law := by
    rw [← finite_integral a.law (fun w => a.proj w v) a.measurable f]
    simp only [P8Hardcore.mean,a.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [he,finite_integral a.law _ (a.cylinder _)]
  apply integral_congr_ae
  filter_upwards [a.cover] with w hw
  simp only [Function.comp_apply,star_read,starGood,msgStar,hw.root rev]
  have hs := hw.sum v (tailIndicator A ∘ fieldMsg G s l k)
  simp only [Function.comp_apply] at hs
  rw [hs]

/-- Local degree control on a tail threshold set gives the upper size
bound. Finite approximants discard violating sites before applying the
bounded-degree-set theorem. -/
theorem CoverLimit.tail_bounded_set (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    {l α K : ℝ} (hd : 0 < d)
    (hfinite : ∀ᶠ k in atTop, ∀ S : Finset (Fin (m k)),
      (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry (F k) i j ≤ K) →
      S.card ≤ 2.01*(m k:ℝ)*L d/d)
    {R : ℕ → ℕ} {x : (V → Bool) → Star d}
    (hl : ∀ᵐ ω ∂ν, Tendsto (fun r => msgStar N v ω l (R r)) atTop (𝓝 (x ω)))
    (hno : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (x ω) i ≠ α)
    (hdeg : ∀ᵐ ω ∂ν, α < (x ω).1 →
      (∑ j, tailIndicator (fun z => α < z) ((x ω).2 j)) ≤ K) :
    (d:ℝ)*(∫ ω, tailIndicator (fun z => α < z) (x ω).1 ∂ν) ≤ 2.01*L d := by
  let A := fun u => α < u
  obtain ⟨φ,hφ,hmean⟩ := h.tail_star_diagonal (l:=l) (R:=R) (x:=x)
  have ht : ∀ᵐ ω ∂ν,
      Tendsto (fun k => starGood A K (msgStar N v ω l (R k))) atTop
        (𝓝 (starGood A K (x ω))) := by
    filter_upwards [hl,hno] with ω hw hω
    have hcoord (i : Option (Fin d)) :
        ∀ᶠ k in atTop, (α < coord (msgStar N v ω l (R k)) i) ↔ α < coord (x ω) i := by
      apply threshold_eventually _ (hω i)
      cases i with
      | none => exact (continuous_fst.tendsto _).comp hw
      | some j => exact ((continuous_apply j).comp continuous_snd |>.tendsto _).comp hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr hcoord] with k hk
    have hh := hk none
    change (A (msgStar N v ω l (R k)).1) ↔ A (x ω).1 at hh
    have he (j : Fin d) : tailIndicator A ((msgStar N v ω l (R k)).2 j) =
        tailIndicator A ((x ω).2 j) := by
      have h' := hk (some j)
      change (A ((msgStar N v ω l (R k)).2 j)) ↔ A ((x ω).2 j) at h'
      simp only [tailIndicator,h']
    unfold starGood
    rw [hh]
    simp_rw [he]
  let p := fun k => fieldMsg (F (φ k)) (σ (φ k)) l (R k)
  let good := fun k => univ.filter (fun i => A (p k i) ∧ rateAdj (F (φ k)) (tailIndicator A ∘ p k) i ≤ K)
  have ht' := (hmean (starGood A K) 1 zero_le_one
    (fun z => by unfold starGood; split <;> norm_num) ht).const_mul (d:ℝ)
  have he : (∫ ω, starGood A K (x ω) ∂ν) = ∫ ω, tailIndicator A (x ω).1 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hdeg] with ω hw
    unfold starGood
    by_cases ha : A (x ω).1
    · rw [if_pos ⟨ha,hw ha⟩,tailIndicator,if_pos ha]
    · rw [if_neg (fun h => ha h.1),tailIndicator,if_neg ha]
  have hcard : Tendsto (fun k => ((good k).card:ℝ)/Transition.N (m (φ k)) d) atTop
      (𝓝 ((d:ℝ)*(∫ ω, tailIndicator A (x ω).1 ∂ν))) := by
    rw [he] at ht'
    apply ht'.congr
    intro k
    rw [RandomCover.starGood_mean (c (φ k)) rev l (R k)]
    unfold good rateAvg Transition.N
    rw [← sum_boole,div_div_eq_mul_div,← mul_div_assoc]
    ring
  apply le_of_tendsto hcard
  filter_upwards [hφ.eventually hpos,hφ.eventually hfinite] with k hk hF
  have hD (i) (hi : i ∈ good k) : ∑ j ∈ good k, adjacencyEntry (F (φ k)) i j ≤ K := by
    have hh := (mem_filter.mp hi).2.2
    apply le_trans _ hh
    unfold rateAdj
    rw [sum_filter]
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ good k
    · have htest := (mem_filter.mp hj).2
      simp [htest.1,htest.2,tailIndicator]
    · have htest : ¬ (A (p k j) ∧ rateAdj (F (φ k)) (tailIndicator A ∘ p k) j ≤ K) :=
        fun hv => hj (mem_filter.mpr ⟨mem_univ _,hv⟩)
      simp only [if_neg htest]
      apply mul_nonneg
      · unfold adjacencyEntry
        split <;> norm_num
      · exact (tailIndicator_unit A _).1
  have hP := (hF (good k) hD)
  apply (div_le_iff₀ (show 0 < Transition.N (m (φ k)) d by unfold Transition.N; positivity)).mpr
  exact hP.trans_eq (by unfold Transition.N; ring)

private theorem rateAvg_edge_flip (f g : Fin n → ℝ) :
    rateAvg (fun i => f i*rateAdj G g i) = rateAvg (fun i => g i*rateAdj G f i) := by
  unfold rateAvg rateAdj
  simp only [mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show adjacencyEntry G j i = adjacencyEntry G i j by unfold adjacencyEntry; rw [G.adj_comm]]
  ring

/-- Edge reversal for bounded scalar tests under the exact empirical tail
star. The graph averages are symmetric before taking limits. -/
theorem CoverLimit.tail_edge_flip (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    {l : ℝ} {R : ℕ → ℕ} {x : (V → Bool) → Star d}
    (f g : ℝ → ℝ) (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hg : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hF : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => f (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (f (coord (x ω) i))))
    (hG : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => g (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (g (coord (x ω) i)))) :
    (∫ ω, starCut f g (x ω) ∂ν) = ∫ ω, starCut g f (x ω) ∂ν := by
  obtain ⟨φ,_,hmean⟩ := h.tail_star_diagonal (l:=l) (R:=R) (x:=x)
  let p := fun k => fieldMsg (F (φ k)) (σ (φ k)) l (R k)
  have hcut (U W : ℝ → ℝ) (hb : ∀ z, 0 ≤ U z ∧ U z ≤ 1) (hc : ∀ z, 0 ≤ W z ∧ W z ≤ 1)
      (hU : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
        Tendsto (fun r => U (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (U (coord (x ω) i))))
      (hW : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
        Tendsto (fun r => W (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (W (coord (x ω) i)))) :
      Tendsto (fun k => rateAvg (fun i => U (p k i)*rateAdj (F (φ k)) (W ∘ p k) i))
        atTop (𝓝 (∫ ω, starCut U W (x ω) ∂ν)) := by
    have ht := hmean (starCut U W) (d:ℝ) (by positivity)
      (fun z => by
        unfold starCut
        have h₀ : 0 ≤ ∑ j, W (z.2 j) := sum_nonneg (fun j _ => (hc _).1)
        have h₁ : ∑ j, W (z.2 j) ≤ d := by
          simpa using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hc (z.2 j)).2)
        rw [abs_of_nonneg (mul_nonneg (hb _).1 h₀)]
        exact (mul_le_of_le_one_left h₀ (hb _).2).trans h₁)
      (by
        filter_upwards [hU,hW] with _ hw hw'
        exact (hw none).mul (tendsto_finset_sum univ fun j _ => hw' (some j)))
    apply ht.congr
    intro k
    exact RandomCover.starCut_mean (c (φ k)) rev l (R k) U W
  exact tendsto_nhds_unique ((hcut f g hf hg hF hG).congr (fun k =>
    rateAvg_edge_flip (f ∘ p k) (g ∘ p k))) (hcut g f hg hf hG hF)

/-- The first/second moment comparison for a bounded field transfers to
the actual Gibbs tail as soon as the corresponding star tests converge. -/
theorem CoverLimit.tail_weighted_half (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    {l C : ℝ} (hd : 0 < d)
    (hweight : ∀ᶠ k in atTop, JointWeightedLower C d (F k))
    {R : ℕ → ℕ} {x : (V → Bool) → Star d}
    (f : ℝ → ℝ) (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 2*jointSmall C) (hc : 2*jointSmall C ≤ 1)
    (hF : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => f (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (f (coord (x ω) i)))) :
    let M := ∫ ω, starCount f (x ω) ∂ν
    (1/2)*((d:ℝ)*M)*M - 8*C*jointSmall C*L d*M ≤
      ∫ ω, starCut f f (x ω) ∂ν := by
  intro M
  obtain ⟨φ,hφ,hmean⟩ := h.tail_star_diagonal (l:=l) (R:=R) (x:=x)
  let p := fun k => fieldMsg (F (φ k)) (σ (φ k)) l (R k)
  have hcount := hmean (starCount f) 1 zero_le_one
    (fun z => by unfold starCount; rw [abs_of_nonneg (hf _).1]; exact (hf _).2.trans hc)
    (hF.mono fun _ hw => hw none)
  have hcount' : Tendsto (fun k => rateAvg (f ∘ p k)) atTop (𝓝 M) :=
    hcount.congr (fun k => RandomCover.starCount_mean (c (φ k)) rev l (R k) f)
  have hcut : Tendsto (fun k => rateAvg (fun i => f (p k i)*rateAdj (F (φ k)) (f ∘ p k) i))
      atTop (𝓝 (∫ ω, starCut f f (x ω) ∂ν)) := by
    have ht := hmean (starCut f f) (d:ℝ) (by positivity)
      (fun z => by
        unfold starCut
        have h₀ : 0 ≤ ∑ j, f (z.2 j) := sum_nonneg (fun j _ => (hf _).1)
        have h₁ : ∑ j, f (z.2 j) ≤ d := by
          simpa using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hf (z.2 j)).2.trans hc)
        rw [abs_of_nonneg (mul_nonneg (hf _).1 h₀)]
        exact (mul_le_of_le_one_left h₀ ((hf _).2.trans hc)).trans h₁)
      (hF.mono fun _ hw => (hw none).mul (tendsto_finset_sum univ fun j _ => hw (some j)))
    exact ht.congr (fun k => RandomCover.starCut_mean (c (φ k)) rev l (R k) f f)
  have hineq : ∀ᶠ k in atTop,
      (1/2)*((d:ℝ)*rateAvg (f ∘ p k))*rateAvg (f ∘ p k) -
        8*C*jointSmall C*L d*rateAvg (f ∘ p k) ≤
      rateAvg (fun i => f (p k i)*rateAdj (F (φ k)) (f ∘ p k) i) := by
    filter_upwards [hφ.eventually hpos,hφ.eventually hweight] with k hk hw
    have hh := hw univ (f ∘ p k) (fun i _ => hf _)
    have hk' : (0:ℝ) < m (φ k) := Nat.cast_pos.mpr hk
    have he := div_le_div_of_nonneg_right hh hk'.le
    simp only [rateAvg,rateAdj,Function.comp_apply,Transition.N,div_div_eq_mul_div] at *
    convert he using 1 <;> ring
  exact le_of_tendsto_of_tendsto
    ((((hcount'.const_mul (d:ℝ)).const_mul (1/2)).mul hcount').sub
      (hcount'.const_mul (8*C*jointSmall C*L d))) hcut hineq

private def moderateWeight (α τ z : ℝ) : ℝ := if τ < z ∧ z ≤ α then z else 0

private theorem moderateWeight_measurable (α τ : ℝ) : Measurable (moderateWeight α τ) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)) measurable_id measurable_const

private theorem tailIndicator_measurable {A : ℝ → Prop} (hA : MeasurableSet {z | A z}) :
    Measurable (tailIndicator A) := Measurable.ite hA measurable_const measurable_const

private theorem integral_starCount {f : ℝ → ℝ} {x : (V → Bool) → Star d}
    (hx : Measurable x) (hf : Measurable f) (hb : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    Integrable (fun ω => starCount f (x ω)) ν := by
  refine (integrable_const (μ:=ν) (1:ℝ)).mono' (hf.comp hx.fst).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [starCount,Real.norm_eq_abs,abs_of_nonneg (hb _).1]
    exact (hb _).2

private theorem integral_starCut {f g : ℝ → ℝ} {x : (V → Bool) → Star d}
    (hx : Measurable x) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hc : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    Integrable (fun ω => starCut f g (x ω)) ν := by
  have hm (j : Fin d) : Measurable (fun ω => g ((x ω).2 j)) :=
    hg.comp ((measurable_pi_apply j).comp hx.snd)
  refine (integrable_const (μ:=ν) (d:ℝ)).mono'
    (((hf.comp hx.fst).mul (Finset.measurable_sum univ fun j _ => hm j)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun ω => by
    unfold starCut
    have h₀ : 0 ≤ ∑ j, g ((x ω).2 j) := sum_nonneg (fun j _ => (hc _).1)
    have h₁ : ∑ j, g ((x ω).2 j) ≤ d := by
      simpa using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hc ((x ω).2 j)).2)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb _).1 h₀)]
    exact (mul_le_of_le_one_left h₀ (hb _).2).trans h₁

private theorem Aligned.row_to_log {l τ : ℝ} {x : Star d}
    (h : Aligned l x) (hl : 0 < l) (hτ : 0 < τ) (hx : τ ≤ x.1) :
    (∑ j, x.2 j) ≤ log (l/τ) := by
  obtain ⟨hp,hp',hn,he⟩ := h.equation hl
  have hθ : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr : 0 < 1-x.1 := sub_pos.mpr (hp'.trans_lt hθ)
  calc
    _ ≤ ∑ j, Field.phi x.1 (x.2 j) :=
      sum_le_sum (fun j _ => Field.phi_lower hp.le (hn j).1.le (hn j).2.2)
    _ = Field.z l x.1 := he.symm
    _ ≤ log (l/τ) := by
      unfold Field.z
      refine log_le_log (by positivity) ?_
      exact (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hl.le (by linarith : 1-x.1 ≤ 1)) hp.le).trans
        (div_le_div_of_nonneg_left hl.le hτ hx)

private theorem tail_small_log {l C τ : ℝ} (hd : 0 < d) (hC : 1 ≤ C)
    (hL : 2000/jointSmall C ≤ L d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : power d (-(jointSmall C/10000))/2 ≤ τ) :
    log (l/τ) ≤ 0.0007*jointSmall C*L d := by
  have ha : 0 < jointSmall C := by unfold jointSmall; positivity
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let D := power d (-(jointSmall C/10000))
  have hD : 0 < D := by unfold D power; positivity
  have ht : 0 < τ := (half_pos hD).trans_le hτ
  calc
    log (l/τ) ≤ log (2.1/D) := by
      apply log_le_log (by positivity)
      exact (div_le_div_of_nonneg_right hl' ht.le).trans
        ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.05) (half_pos hD) hτ).trans_eq
          (by ring))
    _ = log (2.1:ℝ)+jointSmall C/10000*L d := by
      rw [log_div (by norm_num) hD.ne']
      unfold D power
      rw [log_rpow hd']
      unfold L
      ring
    _ ≤ _ := by
      have hh := (div_le_iff₀ ha).mp hL
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2.1),hh]

/-- The strict size and crossing margins for the joint bound follow on the
tail star itself. The zero-mass case uses the empty second finite set. -/
theorem CoverLimit.tail_joint_of_high_mass (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    {l C α τ b : ℝ} (hd : 0 < d) (hC : 1 ≤ C)
    (hL : 2000/jointSmall C ≤ L d) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hα : jointSmall C ≤ α) (hα' : α ≤ 2*jointSmall C)
    (hτ : power d (-(jointSmall C/10000))/2 ≤ τ) (hb : Scale d b)
    (hjoint : ∀ᶠ k in atTop, JointProperty d (jointKappa C) (m k) (F k))
    (hweight : ∀ᶠ k in atTop, JointWeightedLower C d (F k))
    (hfinite : ∀ᶠ k in atTop, ∀ S : Finset (Fin (m k)),
       (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry (F k) i j ≤ (jointDegree C:ℝ)) →
       S.card ≤ 2.01*(m k:ℝ)*L d/d)
    {R : ℕ → ℕ} {x : (V → Bool) → Star d}
    (hx : Measurable x)
    (hlam : ∀ᵐ ω ∂ν, Tendsto (fun r => msgStar N v ω l (R r)) atTop (𝓝 (x ω)))
    (hal : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hno : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (x ω) i ≠ α ∧ coord (x ω) i ≠ τ) :
    let A := tailIndicator (fun z => α < z)
    let B := tailIndicator (fun z => τ < z ∧ z ≤ α)
    let r := (d:ℝ)*(∫ ω, starCount A (x ω) ∂ν)
    let u := (d:ℝ)*(∫ ω, starCount B (x ω) ∂ν)
    let t := (d:ℝ)*(∫ ω, starCut A A (x ω) ∂ν)/2
    0.985*L d ≤ (d:ℝ)*(∫ ω, if τ < (x ω).1 then (x ω).1 else 0 ∂ν) →
      r+u/2 ≤ b+2*jointKappa C*t+power d (-jointKappa C/3) := by
  intro A B r u t hmass
  let a := jointSmall C
  let f := moderateWeight α τ
  let M := ∫ ω, starCount f (x ω) ∂ν
  have ha : 0 < a := by unfold a jointSmall; positivity
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hα₀ : 0 < α := ha.trans_le hα
  have hτ₀ : 0 < τ := (half_pos (by unfold power; positivity : 0 < power d (-(a/10000)))).trans_le hτ
  have hLa : 0 < L d := (div_pos (by norm_num : (0:ℝ) < 2000) ha).trans_le hL
  have ha' : a ≤ 0.000001 := by
    unfold a jointSmall
    exact (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by linarith)
  have hCa : C*a ≤ 0.000001 := by
    unfold a jointSmall
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < C+1)]
    linarith
  have hc : 2*a ≤ 1 := by linarith only [ha']
  have hlog : log (l/τ) ≤ 0.0007*a*L d := tail_small_log hd hC hL hl hl' hτ
  have hA : ∀ z, 0 ≤ A z ∧ A z ≤ 1 := tailIndicator_unit _
  have hB : ∀ z, 0 ≤ B z ∧ B z ≤ 1 := tailIndicator_unit _
  have hmf (z : ℝ) : 0 ≤ f z ∧ f z ≤ 2*a := by
    unfold f moderateWeight
    split
    · rename_i hz
      exact ⟨(hτ₀.trans hz.1).le,hz.2.trans hα'⟩
    · exact ⟨le_rfl,by positivity⟩
  have hcoord : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => coord (msgStar N v ω l (R r)) i) atTop (𝓝 (coord (x ω) i)) := by
    filter_upwards [hlam] with ω hw
    intro i
    cases i with
    | none => exact (continuous_fst.tendsto _).comp hw
    | some j => exact ((continuous_apply j).comp continuous_snd |>.tendsto _).comp hw
  have hlimA : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => A (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (A (coord (x ω) i))) := by
    filter_upwards [hcoord,hno] with ω hw hω
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [threshold_eventually (hw i) (hω i).1] with k hk
    simp only [A,tailIndicator,hk]
  have hlimB : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => B (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (B (coord (x ω) i))) := by
    filter_upwards [hcoord,hno] with ω hw hω
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [threshold_eventually (hw i) (hω i).1,
      threshold_eventually (hw i) (hω i).2] with k hk hk'
    have he : (τ < coord (msgStar N v ω l (R k)) i ∧ coord (msgStar N v ω l (R k)) i ≤ α) ↔
        (τ < coord (x ω) i ∧ coord (x ω) i ≤ α) := by
      simp only [← not_lt,hk,hk']
    by_cases hi : τ < coord (x ω) i ∧ coord (x ω) i ≤ α
    · have hk₀ := he.mpr hi
      simp only [B,tailIndicator,if_pos hi,if_pos hk₀]
    · have hk₀ : ¬(τ < coord (msgStar N v ω l (R k)) i ∧ coord (msgStar N v ω l (R k)) i ≤ α) :=
        fun ha => hi (he.mp ha)
      simp only [B,tailIndicator,if_neg hi,if_neg hk₀]
  have hlimf : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      Tendsto (fun r => f (coord (msgStar N v ω l (R r)) i)) atTop (𝓝 (f (coord (x ω) i))) := by
    filter_upwards [hcoord,hno] with ω hw hω
    intro i
    have hh := hw i
    by_cases hi : τ < coord (x ω) i ∧ coord (x ω) i ≤ α
    · rw [show f (coord (x ω) i) = coord (x ω) i by simp [f,moderateWeight,hi]]
      apply hh.congr'
      filter_upwards [threshold_eventually (hw i) (hω i).1,
        threshold_eventually (hw i) (hω i).2] with k hk hk'
      have he : τ < coord (msgStar N v ω l (R k)) i ∧ coord (msgStar N v ω l (R k)) i ≤ α :=
        ⟨hk'.2 hi.1,le_of_not_gt (fun hlt => (not_lt_of_ge hi.2) (hk.1 hlt))⟩
      simp only [f,moderateWeight,if_pos he]
    · rw [show f (coord (x ω) i) = 0 by simp [f,moderateWeight,hi]]
      apply tendsto_const_nhds.congr'
      filter_upwards [threshold_eventually (hw i) (hω i).1,
        threshold_eventually (hw i) (hω i).2] with k hk hk'
      have he : ¬(τ < coord (msgStar N v ω l (R k)) i ∧ coord (msgStar N v ω l (R k)) i ≤ α) :=
        fun hh => hi ⟨hk'.1 hh.1,le_of_not_gt (fun hlt => (not_lt_of_ge hh.2) (hk.2 hlt))⟩
      simp only [f,moderateWeight,if_neg he]
  have hmA : Measurable A :=
    tailIndicator_measurable (measurableSet_lt measurable_const measurable_id)
  have hmB : Measurable B := tailIndicator_measurable
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const))
  have hmF : Measurable f := moderateWeight_measurable _ _
  have hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => ⟨(hmf z).1,(hmf z).2.trans hc⟩
  have hupper : r ≤ 2.01*L d := by
    apply h.tail_bounded_set rev hpos (l:=l) (α:=α) (K:=(jointDegree C:ℝ)) hd hfinite hlam
      (hno.mono fun _ hw i => (hw i).1)
    filter_upwards [hal] with ω hw hω
    have hden : 0 < l/α := div_pos hl hα₀
    have ht : 0 ≤ log (1.05/a) := log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
    calc
      _ ≤ log (l/α)/α := hw.posterior_high_degree hl hα₀ hα₀ hω.le
      _ ≤ log (1.05/a)/α := div_le_div_of_nonneg_right
        (log_le_log hden ((div_le_div_iff₀ hα₀ ha).mpr
          ((mul_le_mul_of_nonneg_right hl' ha.le).trans
            (mul_le_mul_of_nonneg_left hα (by norm_num))))) hα₀.le
      _ ≤ log (1.05/a)/a := div_le_div_of_nonneg_left ht ha hα
      _ ≤ _ := Nat.le_ceil _
  have hmodUpper : (∫ ω, starCut f f (x ω) ∂ν) ≤ log (l/τ)*M := by
    rw [← integral_const_mul]
    apply integral_mono_ae (integral_starCut hx hmF hmF hf hf)
      ((integral_starCount hx hmF hf).const_mul _)
    filter_upwards [hal] with ω hw
    by_cases hω : τ < (x ω).1 ∧ (x ω).1 ≤ α
    · have hrow : ∑ j, f ((x ω).2 j) ≤ ∑ j, (x ω).2 j := sum_le_sum (fun j _ => by
        unfold f moderateWeight
        split
        · exact le_rfl
        · exact ((hw.equation hl).2.2.1 j).1.le)
      exact (mul_le_mul_of_nonneg_left (hrow.trans (hw.row_to_log hl hτ₀ hω.1.le))
        (hf _).1).trans_eq (mul_comm _ _)
    · simp [starCut,starCount,f,moderateWeight,hω]
  have hmMass : (d:ℝ)*M ≤ 0.001*L d := by
    have hm₀ : 0 ≤ M := integral_nonneg (fun ω => (hf _).1)
    rcases hm₀.eq_or_lt with hm₀|hm₀
    · rw [← hm₀,mul_zero]
      positivity
    have hj := (h.tail_weighted_half rev hpos (l:=l) hd hweight f hmf hc hlimf).trans hmodUpper
    have hcancel : (1/2)*((d:ℝ)*M)-8*C*a*L d ≤ log (l/τ) := by
      apply le_of_mul_le_mul_right _ hm₀
      rw [sub_mul]
      exact hj
    linarith only [hcancel,hlog,mul_le_mul_of_nonneg_right ha' hLa.le,
      mul_le_mul_of_nonneg_right hCa hLa.le,hLa]
  have hlower : 1.9*L d < r := by
    have hcmp : (∫ ω, if τ < (x ω).1 then (x ω).1 else 0 ∂ν) ≤
        0.514*(∫ ω, starCount A (x ω) ∂ν)+M := by
      rw [← integral_const_mul,← integral_add ((integral_starCount hx hmA hA).const_mul _)
        (integral_starCount hx hmF hf)]
      have hi : Integrable (fun ω => if τ < (x ω).1 then (x ω).1 else 0) ν := by
        refine (integrable_const (μ:=ν) (1:ℝ)).mono'
          ((Measurable.ite (measurableSet_lt measurable_const hx.fst) hx.fst measurable_const).aestronglyMeasurable) ?_
        filter_upwards [hal] with ω hw
        split
        · rw [Real.norm_eq_abs,abs_of_nonneg (hw.equation hl).1.le]
          exact (hw.equation hl).2.1.trans (by apply (div_le_iff₀ (by positivity)).mpr; linarith)
        · simp
      have he := integral_mono_ae hi (((integral_starCount hx hmA hA).const_mul (0.514:ℝ)).add
        (integral_starCount hx hmF hf))
      apply he
      filter_upwards [hal] with ω hw
      have hθ : (x ω).1 ≤ 0.514 := (hw.equation hl).2.1.trans
        ((div_le_iff₀ (by positivity)).mpr (by linarith))
      by_cases hs : τ < (x ω).1
      · by_cases hαx : α < (x ω).1
        · have hnot : ¬(τ < (x ω).1 ∧ (x ω).1 ≤ α) := fun h' => (not_le_of_gt hαx) h'.2
          have hf₀ : f (x ω).1 = 0 := if_neg hnot
          have hA₁ : A (x ω).1 = 1 := if_pos hαx
          simpa only [Pi.add_apply,starCount,hs,if_true,hf₀,hA₁,mul_one,add_zero] using hθ
        · simp [hs,starCount,A,tailIndicator,f,moderateWeight,hαx,le_of_not_gt hαx]
      · have hh : 0 ≤ (0.514:ℝ)*A (x ω).1 := mul_nonneg (by norm_num) (hA _).1
        simpa [hs,starCount,f,moderateWeight] using hh
    have hcomp := mul_le_mul_of_nonneg_left hcmp hd'.le
    unfold r
    nlinarith only [hmass,hcomp,hmMass,hLa]
  have hcut : (∫ ω, starCut B A (x ω) ∂ν) ≤ (0.0007*L d)*(∫ ω, starCount B (x ω) ∂ν) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (integral_starCut hx hmB hmA hB hA)
      ((integral_starCount hx hmB hB).const_mul _)
    filter_upwards [hal] with ω hw
    by_cases hh : τ < (x ω).1 ∧ (x ω).1 ≤ α
    · have hdeg := hw.posterior_high_degree hl hα₀ hτ₀ hh.1.le
      have hnum : log (l/τ)/α ≤ 0.0007*L d := by
        apply (div_le_iff₀ hα₀).mpr
        exact hlog.trans (by nlinarith only [mul_le_mul_of_nonneg_right hα hLa.le])
      have hb₀ : B (x ω).1 = 1 := if_pos hh
      simpa only [starCut,starCount,hb₀,mul_one,one_mul] using hdeg.trans hnum
    · simp [starCut,starCount,B,tailIndicator,hh]
  have hcross : u = 0 ∨
       (d:ℝ)*(∫ ω, starCut A B (x ω) ∂ν) < 0.001*L d*u := by
    have hu : 0 ≤ u := mul_nonneg hd'.le (integral_nonneg (fun ω => (hB _).1))
    rcases hu.eq_or_lt with hu|hu
    · exact Or.inl hu.symm
    · right
      rw [h.tail_edge_flip rev A B hA hB hlimA hlimB]
      have hcut' := mul_le_mul_of_nonneg_left hcut hd'.le
      unfold u at *
      nlinarith only [hcut',mul_pos hLa hu]
  exact h.tail_joint_of_margins rev hpos hd hb hjoint _ _
    (fun _ hu hv => (not_lt_of_ge hv.2) hu) hlimA hlimB hlower
    (hupper.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hLa)) hcross

/-- The joint size display for the actual tail posterior in the
high-occupation regime with nonatom thresholds. -/
def TailJointHighMass (N : V → Fin d → V) (v : V) (ν : Measure (V → Bool))
    (C b : ℝ) : Prop :=
  ∃ x : (V → Bool) → Star d, (∀ i : Option (Fin d),
    TailPosterior N ν (site N v i) (fun ω => coord (x ω) i)) ∧
  ∀ α τ : ℝ, jointSmall C ≤ α → α ≤ 2*jointSmall C →
    power d (-(jointSmall C/10000))/2 ≤ τ →
    (∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (x ω) i ≠ α ∧ coord (x ω) i ≠ τ) →
    let A := tailIndicator (fun z => α < z)
    let B := tailIndicator (fun z => τ < z ∧ z ≤ α)
    let r := (d:ℝ)*(∫ ω, starCount A (x ω) ∂ν)
    let u := (d:ℝ)*(∫ ω, starCount B (x ω) ∂ν)
    let t := (d:ℝ)*(∫ ω, starCut A A (x ω) ∂ν)/2
    0.985*L d ≤ (d:ℝ)*(∫ ω, if τ < (x ω).1 then (x ω).1 else 0 ∂ν) →
      r+u/2 ≤ b+2*jointKappa C*t+power d (-jointKappa C/3)

theorem GibbsBalls.posterior_joint_high_mass {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
    (h : GibbsBalls a ν l hl) (hc : CoverLimit N v c ν id)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    {C b : ℝ} (hd : 0 < d) (hC : 1 ≤ C) (hL : 2000/jointSmall C ≤ L d)
    (hp : 0 < l) (hp' : l ≤ 1.05) (hb : Scale d b)
    (hjoint : ∀ᶠ k in atTop, JointProperty d (jointKappa C) (m k) (F k))
    (hweight : ∀ᶠ k in atTop, JointWeightedLower C d (F k))
    (hfinite : ∀ᶠ k in atTop, ∀ S : Finset (Fin (m k)),
       (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry (F k) i j ≤ (jointDegree C:ℝ)) →
       S.card ≤ 2.01*(m k:ℝ)*L d/d) : TailJointHighMass N v ν C b := by
  let g := h.balls v
  obtain ⟨x,φ,_,hφ,ht⟩ := g.shell.subsequence
  let y := posteriorStar N v l φ
  have hu (i : Option (Fin d)) := h.tail_coord v i hφ (ht.mono fun _ hw => hw.1)
  have htail (i : Option (Fin d)) : TailPosterior N ν (site N v i) (fun ω => coord (y ω) i) := by
    cases i with
    | none => exact (hu none).1
    | some j => exact (hu (some j)).1
  have hyx : ∀ᵐ ω ∂ν, y ω = x ω := by
    filter_upwards [ae_all_iff.mpr (fun i => (hu i).2)] with ω hw
    exact Prod.ext (hw none) (funext fun j => hw (some j))
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (y ω)) := by
    filter_upwards [hyx,ht] with ω hω hw
    rw [hω]
    exact hw.1.congr (fun k => h.field v (φ k) ω)
  have hal : ∀ᵐ ω ∂ν, Aligned l (y ω) := by
    filter_upwards [hyx,ht] with ω hω hw
    rw [hω]
    exact (aligned_closed d l).mem_of_tendsto hw.2
      (Eventually.of_forall fun k => g.aligned hd hp (φ k) ω)
  have hm (i : Option (Fin d)) : Measurable (fun ω => coord (y ω) i) :=
    ((htail i).1 0).mono (outside_sub _) le_rfl
  have hy : Measurable y := (hm none).prodMk (measurable_pi_lambda _ fun j => hm (some j))
  refine ⟨y,htail,?_⟩
  intro α τ hα hα' hτ hno
  exact hc.tail_joint_of_high_mass a.rev hpos hd hC hL hp hp' hα hα' hτ hb hjoint
    hweight hfinite hy hlim hal hno

/-- Actual Gibbs tail on the ordinary regular tree, with the finite
joint-count, weighted-cut and bounded-degree size events. -/
def OrdinaryTailJointHighMass : Prop :=
  ∀ (V : Type) (d : ℕ) (T : SimpleGraph V) (N : V → Fin d → V) (v : V)
    (a : Forward N), TreePorts T N → TreeShape a →
  ∀ (m : ℕ → ℕ) (F : ∀ k, Graph (m k)) (σ : ∀ k, Fin (m k) → Bool)
    (c : ∀ k, RandomCover N v (F k) (σ k))
    (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
    CoverLimit N v c ν id → (∀ᶠ k in atTop, 0 < m k) →
  ∀ l C b : ℝ, 0 < d → 1 ≤ C → 2000/jointSmall C ≤ L d →
    0 < l → l ≤ 1.05 → Scale d b → TreeGibbs T ν l →
    (∀ᶠ k in atTop, JointProperty d (jointKappa C) (m k) (F k)) →
    (∀ᶠ k in atTop, JointWeightedLower C d (F k)) →
    (∀ᶠ k in atTop, ∀ S : Finset (Fin (m k)),
       (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry (F k) i j ≤ (jointDegree C:ℝ)) →
       S.card ≤ 2.01*(m k:ℝ)*L d/d) →
    TailJointHighMass N v ν C b

theorem ordinary_tail_joint_high_mass_proved : OrdinaryTailJointHighMass := by
  intro V d T N v a hports ht m F σ c ν hν hcover hpos l C b hd hC hL hl hl' hb hG
    hjoint hweight hfinite
  exact ((hports.gibbs_iff.mp hG).balls ht hl.le).posterior_joint_high_mass hcover hpos
    hd hC hL hl hl' hb hjoint hweight hfinite

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_star_diagonal
#print axioms Transition.Band.Aligned.posterior_high_degree
#print axioms Transition.Band.CoverLimit.tail_joint_of_margins
#print axioms Transition.Band.GibbsBalls.posterior_joint_size_of_margins
#print axioms Transition.Band.CoverLimit.tail_bounded_set
#print axioms Transition.Band.CoverLimit.tail_edge_flip
#print axioms Transition.Band.CoverLimit.tail_weighted_half
#print axioms Transition.Band.CoverLimit.tail_joint_of_high_mass
#print axioms Transition.Band.GibbsBalls.posterior_joint_high_mass
#print axioms Transition.Band.ordinary_tail_joint_high_mass_proved
