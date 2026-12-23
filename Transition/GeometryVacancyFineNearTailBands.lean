import Transition.GeometryVacancyFineNearTailMass
import Transition.GeometryVacancyFineStrict

namespace Transition.Field.Fine.Refined
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy Band
open scoped Topology

private theorem close_of_saturation {d n : ℕ} {G : Graph n} {l s a z : ℝ} {p : Fin n → ℝ}
    (q : Degree d) (hs : Scale d s) (e : Supersolution G l p)
    (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (hl : l ≤ exp (5*log (L d)/L d)) (hg : Rate.Event d n G)
    (hm : L d-0.2 ≤ B d (level a p) p)
    (h : Bounds d (l/(1+l)) s z (size d (strong p)) (size d (level a p))
      (B d (strong p) p) (B d (level a p) p)) :
    Close d s (l/(1+l)) p := by
  have he := hg.1 (strong p) ∅ (by simp) (strong_zero e hθ')
  simp only [cutCount,sum_empty,sum_const_zero,card_empty,Nat.cast_zero,zero_div] at he
  have h₁ := Rate.upper q.pos hs (by linarith only [h.2.1,q.hL] : 0 < size d (strong p)) he
  have h₂ := deficit_lower (d:=d) e hθ
  change 0.0015*(size d (strong p)-size d (top p)) ≤ deficit d (l/(1+l)) p at h₂
  have h₃ := size_mono d (top_sub p)
  have h₄ := h.2.2.2.2
  rw [strong_mass d p (l/(1+l))] at h₄
  have h₅ : power d (-0.01) ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
  have h₆ : deficit d (l/(1+l)) p + 0.04*max 0 (s-size d (strong p)) ≤
      0.0000006*L d+2*log (L d) := by
    linarith only [h₄,hm,theta_scale q hs e.activity hl,q.loglo,q.hL,h₅]
  have hs' := (scale_sandwich q.pos q.hL hs).2.2
  have ht : 1.9999*L d ≤ size d (strong p) := by
    linarith only [h₂,h₃,h₆,hs',q.loghi,q.hL,le_max_right (0:ℝ) (s-size d (strong p))]
  have hv : 1.9994*L d ≤ size d (top p) := by
    linarith only [h₂,h₆,ht,q.loghi,q.hL,le_max_left (0:ℝ) (s-size d (strong p))]
  exact ⟨ht,h₁,hv,h₃,h₂,h₆⟩

variable {V : Type} {d : ℕ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}
  {x : (V → Bool) → Star d} {v : V} {l s : ℝ}

def TailBandCounts (d : ℕ) (θ s : ℝ) (t₀ t₁ t₂ t₃ t₄ t₅ tstar b₀ b₅ : ℝ)
    (a₂ a₃ a₄ : ℝ) : Prop :=
  let D := θ*t₀-b₀
  let z := max 0 (s-t₀)
  let z' := max 0 (s-tstar)
  (1.9999*L d ≤ t₀ ∧ t₀ ≤ s+1/d ∧ 1.9994*L d ≤ tstar ∧ tstar ≤ t₀ ∧
    0.0015*(t₀-tstar) ≤ D ∧ D+0.04*z ≤ 0.0000006*L d+2*log (L d)) ∧
  0.35*(t₁-t₀) ≤ 0.468*z+power d (-0.241) ∧
  0.00001*(t₂-t₁)+a₂*(t₃-t₂)+a₃*(t₄-t₃)+a₄*(t₅-t₄) ≤
    0.0001*z'+7*power d (-0.241) ∧
  t₅ ≤ L d^4 ∧
  b₅ ≤ b₀+0.468*z+0.0001*z'+8*power d (-0.241) ∧
  b₅ ≤ θ*s-0.5*D-0.02*z+9*power d (-0.241)

/-- The five bands and the top group are passed through the strict
cutoff limit together. Shrinking the finite fields treats atoms at the
fixed cutoffs while retaining the finite graph hypotheses. -/
theorem Realization.tail_band_counts (h : Realization F l ν v x p)
    (q : Degree d) (r : Ready d β) (r' : Ready d α) (hs : Scale d s)
    (hg : ∀ᶠ k in atTop, Event d (n k) (F k))
    (hentry : ∀ᶠ k in atTop, Entry d (n k) (F k))
    (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (hl : l ≤ exp (5*log (L d)/L d))
    {a₂ a₃ a₄ a₅ : ℝ} (ha : Levels d a₂ a₃ a₄ a₅) :
    let T := fun a => (d:ℝ)*limitTest x ν a false
    let B := fun a => (d:ℝ)*limitTest x ν a true
    TailBandCounts d (l/(1+l)) s (T 0.35) (T 0.00001) (T a₂) (T a₃) (T a₄) (T a₅)
      (T 0.498) (B 0.35) (B a₅) a₂ a₃ a₄ := by
  intro T B
  letI := stages_nonempty
  let θ := l/(1+l)
  let S (a : ℝ) (u : ℕ × ℕ) := size d (level a (fieldAt p u))
  let W (a : ℝ) (u : ℕ × ℕ) := Field.B d (level a (fieldAt p u)) (fieldAt p u)
  have hS (a : ℝ) (h₀ : 0 < a) : Tendsto (S a) stages (𝓝 (T a)) :=
    size_law h₀ h
  have hW (a : ℝ) (h₀ : 0 < a) : Tendsto (W a) stages (𝓝 (B a)) := weight_law h₀ h
  have hpos (γ a : ℝ) (ha : Holds d γ a) : 0 < a :=
    (half_pos (rpow_pos_of_pos q.hp _)).trans_le ha.1
  have h₀ := hS 0.35 (by norm_num)
  have h₁ := hS 0.00001 (by norm_num)
  have h₂ := hS a₂ (hpos _ _ ha.ha)
  have h₃ := hS a₃ (hpos _ _ ha.hb)
  have h₄ := hS a₄ (hpos _ _ ha.hc)
  have h₅ := hS a₅ (hpos _ _ ha.hf)
  have htop := hS 0.498 (by norm_num)
  have hb₀ := hW 0.35 (by norm_num)
  have hb₅ := hW a₅ (hpos _ _ ha.hf)
  have hD := (h₀.const_mul θ).sub hb₀
  have hz := (tendsto_const_nhds (x:=(0:ℝ))).max (h₀.const_sub s)
  have hz' := (tendsto_const_nhds (x:=(0:ℝ))).max (htop.const_sub s)
  have hshr := shrink_limit.comp stages_fst
  have hm := h.vanish.const_mul (d:ℝ)
  rw [mul_zero] at hm
  have hclose : ∀ᶠ u in stages,
      Close d s θ (fieldAt p u) := by
    filter_upwards [hshr.eventually (lt_mem_nhds (by norm_num : (0.9999999:ℝ)<1)),
      (hshr.mul_const (L d-0.1)).eventually (lt_mem_nhds (by simp; linarith :
        L d-0.2 < 1*(L d-0.1))),
      stages_snd.eventually h.high,stages_snd.eventually hg,stages_snd.eventually hentry,
      stages_snd.eventually (hm.eventually (gt_mem_nhds zero_lt_one))]
      with u hu hz₀ hkh hkg hke hkm
    have hh : (d:ℝ)/n u.2*totalMismatch (F u.2) l (p u.2) ≤ 1 := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact hkm.le
    change 0.9999999 < shrink u.1 at hu
    have he := down_data (h.localData u.2) (by linarith : 0 < shrink u.1) (shrink_range u.1).2
    have hmass := endpoint_mass r r' (h.localData u.2) hkh hs hke hh hu.le
      (le_rfl : power d (-β) ≤ power d (-β))
    have hb := finite_bounds r he hs hθ hθ' hkg.1.2.2
      (half_le_self (rpow_nonneg q.hp.le _)) le_rfl hu.le hmass
    exact close_of_saturation q hs he hθ hθ' hl hkg.2.1 (hz₀.le.trans hb.1) hb
  have hsecond : ∀ᶠ u in stages, Second d s θ a₂ a₃ a₄ a₅ (fieldAt p u) := by
    filter_upwards [hclose,hshr.eventually (lt_mem_nhds zero_lt_one),stages_snd.eventually hg]
      with u hc hu hgu
    exact second q ha hs (down_data (h.localData u.2) hu (shrink_range u.1).2)
      hθ hθ' hc hgu.2.1
  have hsubst (a b : ℝ) (hab : a ≤ b) (u : ℕ × ℕ) :
      size d (band a b (fieldAt p u)) = S a u - S b u := by
    have he := level_size d (fieldAt p u) hab
    change S a u = S b u+size d (band a b (fieldAt p u)) at he
    linarith only [he]
  obtain ⟨ha₂,ha₃,ha₄,ha₅⟩ := ha.order q
  have hc : ∀ᶠ u in stages,
      TailBandCounts d θ s (S 0.35 u) (S 0.00001 u) (S a₂ u) (S a₃ u) (S a₄ u)
        (S a₅ u) (S 0.498 u) (W 0.35 u) (W a₅ u) a₂ a₃ a₄ := by
    filter_upwards [hclose,hsecond] with u hc ht
    have hd := strong_mass d (fieldAt p u) θ
    change W 0.35 u = θ*S 0.35 u-deficit d θ (fieldAt p u) at hd
    have he : θ*S 0.35 u-W 0.35 u = deficit d θ (fieldAt p u) := by linarith
    unfold TailBandCounts
    rw [he]
    refine ⟨hc,?_,?_,ht.2.2⟩
    · rw [← hsubst _ _ (by norm_num : (0.00001:ℝ) ≤ 0.35)]
      exact ht.1
    · rw [← hsubst _ _ ha₂,← hsubst _ _ ha₃,← hsubst _ _ ha₄,← hsubst _ _ ha₅]
      exact ht.2.1
  refine ⟨⟨ge_of_tendsto h₀ (hc.mono fun _ h => h.1.1),
    le_of_tendsto h₀ (hc.mono fun _ h => h.1.2.1),
    ge_of_tendsto htop (hc.mono fun _ h => h.1.2.2.1),
    le_of_tendsto_of_tendsto htop h₀ (hc.mono fun _ h => h.1.2.2.2.1),
    le_of_tendsto_of_tendsto ((h₀.sub htop).const_mul _) hD (hc.mono fun _ h => h.1.2.2.2.2.1),
    le_of_tendsto (hD.add (hz.const_mul _)) (hc.mono fun _ h => h.1.2.2.2.2.2)⟩,?_,?_,?_,?_,?_⟩
  · exact le_of_tendsto_of_tendsto ((h₁.sub h₀).const_mul _) ((hz.const_mul _).add_const _)
      (hc.mono fun _ h => h.2.1)
  · exact le_of_tendsto_of_tendsto
      ((((h₂.sub h₁).const_mul _).add ((h₃.sub h₂).const_mul _)).add
        ((h₄.sub h₃).const_mul _)|>.add ((h₅.sub h₄).const_mul _))
      ((hz'.const_mul _).add_const _) (hc.mono fun _ h => h.2.2.1)
  · exact le_of_tendsto h₅ (hc.mono fun _ h => h.2.2.2.1)
  · exact le_of_tendsto_of_tendsto hb₅
      (((hb₀.add (hz.const_mul _)).add (hz'.const_mul _)).add_const _)
      (hc.mono fun _ h => h.2.2.2.2.1)
  · exact le_of_tendsto_of_tendsto hb₅
      ((((hD.const_mul _).const_sub (θ*s)).sub (hz.const_mul _)).add_const _)
      (hc.mono fun _ h => h.2.2.2.2.2)

/-- The close-to-extremal and five-band estimates at the actual tail
posterior of a nonhomogeneous empirical Gibbs limit. -/
def ExactTailBandProfile (d : ℕ) (T : SimpleGraph V) (v : V)
    (ν : Measure (V → Bool)) (s l : ℝ) : Prop :=
  ∃ (N : V → Fin d → V) (p : (V → Bool) → ℝ),
    TreePorts T N ∧ TailPosterior N ν v p ∧
    let t := fun a => (d:ℝ)*∫ ω, (if a < p ω then (1:ℝ) else 0) ∂ν
    let b := fun a => (d:ℝ)*∫ ω, upper a (p ω) ∂ν
    (∀ a, Holds d β a → Bounds d (l/(1+l)) s 1 (t 0.35) (t a) (b 0.35) (b a)) ∧
    (∀ a₂ a₃ a₄ a₅, Levels d a₂ a₃ a₄ a₅ →
      TailBandCounts d (l/(1+l)) s (t 0.35) (t 0.00001) (t a₂) (t a₃) (t a₄) (t a₅)
        (t 0.498) (b 0.35) (b a₅) a₂ a₃ a₄)

def ExactTailBandRefinement (d : ℕ) : Prop :=
  GraphSequenceProperty d (fun n G => Event d n G ∧ Entry d n G) (fun T v ν l =>
    l ≤ exp (5*log (L d)/L d) → ∀ s, Scale d s →
      ¬TreeMarkovLaw T d ν l → ExactTailBandProfile d T v ν s l)

theorem exact_tail_band_refinement (q : Degree d) (r : Regime d)
    (r₁ : Ready d β) (r₂ : Ready d α) : ExactTailBandRefinement d := by
  intro V _ T v ht hreg m F hg σ c ν hν ha l hlow hG hu s hs hne
  letI := hν
  obtain ⟨hl₀,hθ,hθ',ψ,x,p,hψ,hp,N,φ,hN,hφ,hlim⟩ :=
    tree r ht hreg (hg.mono fun _ hk => hk.1.1) ha hlow hu hG hne
  have hl : 0 < l := by linarith
  obtain ⟨a⟩ := hN.forward
  have hb := (hN.gibbs_iff.mp hG).balls (treeShape_of_isAcyclic hN a ht.2) hl.le
  obtain ⟨hpost,heq⟩ := hb.tail v hφ (x:=x) (by
    filter_upwards [hlim] with ω hw
    exact hw.congr fun k => (hb.field v (φ k) ω).symm)
  let u := tailField N v l φ
  have ht (a : ℝ) :
      (∫ ω, (if a < u ω then (1:ℝ) else 0) ∂ν) = limitTest x ν a false := by
    apply integral_congr_ae
    filter_upwards [heq] with ω hw
    simp [u,hw,limitTest,test]
  have hw (a : ℝ) : (∫ ω, upper a (u ω) ∂ν) = limitTest x ν a true := by
    apply integral_congr_ae
    filter_upwards [heq] with ω he
    by_cases hcut : a < (x ω).1 <;> simp [u,he,upper,test,hcut]
  refine ⟨N,u,hN,hpost,?_,?_⟩
  · intro a ha
    simp only [ht,hw]
    have hes : ∀ᶠ k in atTop, Entry d (m k) (F k) ∧ SaturationEvent d (m k) (F k) :=
      hg.mono fun _ hk => ⟨hk.2,hk.1.1.2.2⟩
    exact strict r₁ r₂ hs hp hθ hθ' (hψ.eventually hes) ha.1 ha.2
  · intro a₂ a₃ a₄ a₅ ha
    simp only [ht,hw]
    exact Realization.tail_band_counts hp q r₁ r₂ hs (hψ.eventually (hg.mono fun _ hk => hk.1))
      (hψ.eventually (hg.mono fun _ hk => hk.2)) hθ hθ' hu ha

def RefinedTailBandsWhp : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun n G => Event d n G ∧ Entry d n G) ∧
    ExactTailBandRefinement d

theorem refined_tail_bands_whp_proved : RefinedTailBandsWhp := by
  filter_upwards [degree_large,regime_eventually,event_whp,entry_whp,fine_ready] with d hd hr he hn hr'
  exact ⟨Vacancy.joint_event he hn,exact_tail_band_refinement hd hr hr'.1 hr'.2⟩

end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Realization.tail_band_counts
#print axioms Transition.Field.Fine.Refined.refined_tail_bands_whp_proved
