import Transition.Anchors
import Transition.RelaxedAnchorMove

namespace Transition.Relaxed

noncomputable section
open Classical Real Filter P8Hardcore
open scoped Topology

variable {n d m : ℕ} {a : ℝ}

/-- Positive pairing probability, even exponentially small at the displayed
rate, suffices to amplify existence with the specified linear size loss. -/
theorem farAnchor_of_exponential_existence (hd : 0 < d) (ha : 0 < a) (ha' : a ≤ 1)
    (h : exp (-(a^2/(64*d))*n) ≤
      uniformFunctionPairingProb n d (fun p => 0 < anchorCount m p)) :
    uniformFunctionPairingProb n d (farAnchor m a) ≤ exp (-(a^2/(64*d))*n) := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain hE := witness_of_prob ((exp_pos _).trans_le h)
  let t := a/(16*d)
  have ht : 2*t ≤ 1 := by
    rw [show 2*t = a/(8*d) by unfold t; ring, div_le_one (by positivity)]
    linarith
  have hm := pairingProb_mono (test := farAnchor m a)
    (fun q hq => hq _ (switchDist_reach hE q))
  have hh := (mul_le_mul hm h (exp_nonneg _) (by unfold uniformFunctionPairingProb; positivity)).trans
    (switch_tail hE (show 0 ≤ t by unfold t; positivity) ht (a*n))
  rw [show 8*(n:ℝ)*d*t^2-a*n*t = 2*(-(a^2/(64*d))*n) by
    unfold t; field_simp; ring, two_mul, exp_add] at hh
  exact le_of_mul_le_mul_right hh (exp_pos _)

/-- Amplify a pairing-model existence bound and condition on simplicity. -/
theorem anchor_whp_of_exponential_existence (hd : 0 < d) (m b : ℕ → ℕ)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hsize : ∀ᶠ n : ℕ in atTop, (b n:ℝ)+4*(a*n) ≤ m n)
    (hex : ∀ᶠ n : ℕ in atTop, Even (n*d) → exp (-(a^2/(64*d))*n) ≤
      uniformFunctionPairingProb n d (fun p => 0 < anchorCount (m n) p)) :
    WithHighProbabilityDegree d fun n G => ∃ S : State G, S.val.card = b n := by
  have hrate : 0 < a^2/(64*d) := by positivity
  have hdecay : Tendsto (fun n : ℕ => exp (-(a^2/(64*d))*(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hrate)
  apply function_pairing_whp d _ (fun n p => (b n:ℝ)+4*(a*n) > m n ∨ farAnchor (m n) a p)
  · intro n p hf
    by_cases h0 : (b n:ℝ)+4*(a*n) > m n
    · exact Or.inl h0
    right
    intro k hk
    apply le_of_not_gt
    intro hlt
    have h1 : (b n:ℝ)+4*k ≤ m n := by linarith only [not_lt.mp h0,hlt]
    exact hf (anchor_survives p hk (by exact_mod_cast h1))
  · intro ε hε
    filter_upwards [hsize,hex,hdecay.eventually (gt_mem_nhds hε)] with n hs he hd' hparity
    refine (pairingProb_mono (test' := farAnchor (d := d) (n := n) (m n) a)
      (fun p hp => hp.resolve_left (not_lt.mpr hs))).trans ?_
    exact (farAnchor_of_exponential_existence hd ha ha' (he hparity)).trans hd'.le

/-- State the amplification in the units of the independence ratio. -/
theorem maximumSize_whp_of_exponential_existence (hd : 0 < d) {y : ℝ}
    (hy : 0 ≤ y) (ha : 0 < a) (ha' : a ≤ 1)
    (hex : ∀ᶠ n : ℕ in atTop, Even (n*d) → exp (-(a^2/(64*d))*n) ≤
      uniformFunctionPairingProb n d
        (fun p => 0 < anchorCount ⌊(y+8*a)*(n:ℝ)⌋₊ p)) :
    WithHighProbabilityDegree d fun n G => y ≤ (maximumSize G:ℝ)/n := by
  have hsize : ∀ᶠ n : ℕ in atTop,
      (⌈y*(n:ℝ)⌉₊:ℝ)+4*(a*n) ≤ (⌊(y+8*a)*(n:ℝ)⌋₊:ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/a))] with n hn
    have hn' := (div_le_iff₀ ha).mp hn
    linarith only [hn', Nat.ceil_lt_add_one (mul_nonneg hy (Nat.cast_nonneg n)),
      Nat.lt_floor_add_one ((y+8*a)*(n:ℝ))]
  have h := anchor_whp_of_exponential_existence hd
    (fun n => ⌊(y+8*a)*(n:ℝ)⌋₊) (fun n => ⌈y*(n:ℝ)⌉₊) ha ha' hsize hex
  intro ε hε
  obtain ⟨k,hk⟩ := h ε hε
  refine ⟨max k 1, fun n hn he hdn =>
    (hk n ((le_max_left k 1).trans hn) he hdn).trans (prob_mono fun G hG => ?_)⟩
  obtain ⟨S,hS⟩ := hG
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ hn').mpr
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  change S.val.card = ⌈y*(n:ℝ)⌉₊ at hS
  rw [← hS]
  exact Finset.le_sup (f := fun T : State G => T.val.card) (Finset.mem_univ S)

/-- The pending sharp-scale estimate only has to give an exponentially small
probability of a pairing anchor at the indicated density. The amplification
costs one additional unit of `L²/d` in the units of `SharpIndependence`. -/
theorem sharpIndependence_of_exponential_existence {C : ℝ} (hC : 0 < C)
    (hex : ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s →
      ∀ᶠ n : ℕ in atTop, Even (n*d) →
        exp (-(((L d/d)^2/8)^2/(64*d))*n) ≤
          uniformFunctionPairingProb n d
            (fun p => 0 < anchorCount ⌊((s-C*(L d)^2/d)/d)*(n:ℝ)⌋₊ p)) :
    SharpIndependence := by
  refine ⟨C+1, by positivity, ?_⟩
  have hsmall : Tendsto (fun d : ℕ => L d/d) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hex,large_degree,hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),
    hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1/(C+1) by positivity))] with d he hd hr ht
  obtain ⟨s,hs,hlo,_⟩ := scale_exists_bounds hd.1 hd.2
  let a := (L d/d)^2/8
  let y := (s-(C+1)*(L d)^2/d)/d
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hL : 0 < L d := by linarith [hd.2]
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    have h := pow_le_pow_left₀ (show 0 ≤ L d/d by positivity) hr.le 2
    unfold a
    linarith only [h, show (1:ℝ)^2 = 1 by norm_num]
  have hy : 0 ≤ y := by
    have h := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp ht
    have hh := mul_le_mul_of_nonneg_right h.le hL.le
    rw [show (L d/d*(C+1))*L d = (C+1)*(L d)^2/d by ring] at hh
    exact div_nonneg (by linarith [hlo]) hD.le
  have hya : y+8*a = (s-C*(L d)^2/d)/d := by unfold y a; ring
  have h := maximumSize_whp_of_exponential_existence (y := y) hd.1 hy ha ha'
    (by simpa only [hya] using he s hs)
  intro ε hε
  obtain ⟨k,hk⟩ := h ε hε
  refine ⟨k, fun n hn he hdn => (hk n hn he hdn).trans (prob_mono fun G hG u hu => ?_)⟩
  rw [scale_unique hd.1 hu hs]
  have hh := mul_le_mul_of_nonneg_right hG hD.le
  rwa [show y*d = s-(C+1)*(L d)^2/d by unfold y; rw [div_mul_cancel₀ _ hD.ne'],
    show (maximumSize G:ℝ)/n*d = (maximumSize G:ℝ)/N n d by unfold N; rw [div_div_eq_mul_div, div_mul_eq_mul_div]] at hh

end
end Transition.Relaxed

#print axioms Transition.Relaxed.anchor_whp_of_exponential_existence
#print axioms Transition.Relaxed.maximumSize_whp_of_exponential_existence
#print axioms Transition.Relaxed.sharpIndependence_of_exponential_existence
