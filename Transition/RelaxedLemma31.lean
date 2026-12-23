import Transition.RelaxedAnchorUniform
namespace Transition.Relaxed
open Real Finset Filter
noncomputable section
open Classical
variable {n d m : ℕ} {w K : ℝ}

def rootW (d : ℕ) (w : ℝ) := 0 < w ∧ w*exp w = exp 1*d/2

theorem double_root : rootW d w ↔ Scale d (2*w) := by
  constructor
  · intro hw
    have h : 0 < w := hw.1
    have he : exp 1*d/(2*w) = exp w := (div_eq_iff (by positivity)).mpr (by linarith [hw.2])
    exact ⟨by positivity,by rw [he,log_exp]; ring⟩
  · intro hs
    have hp : 0 < w := by linarith [hs.1]
    have hd : 0 < d := by
      by_contra! hh
      have hh' := hs.2
      simp [Nat.eq_zero_of_le_zero hh] at hh'
      linarith
    have he := congrArg Real.exp hs.2
    rw [exp_log (by positivity),show 2*w/2=w by ring] at he
    exact ⟨hp,by linarith [(div_eq_iff (by positivity : (2:ℝ)*w ≠ 0)).mp he]⟩

theorem rootW_unique (hd : 0 < d) (hl : 100000000 ≤ L d) : ∃! w, rootW d w := by
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd hl
  refine ⟨s/2,double_root.mpr (by rwa [show 2*(s/2)=s by ring]),?_⟩
  intro y hy
  linarith [scale_unique hd (double_root.mp hy) hs]

def tested (T : Finset (Fin n) → Pairing n d → Prop) (m : ℕ) (K : ℝ) :=
  ∀ S : Finset (Fin n), S.card = m →
    (n:ℝ)^(-K) ≤ uniformFunctionPairingProb n d (fun p => noInternalPairs S p ∧ T S p) /
      uniformFunctionPairingProb n d (noInternalPairs S)

theorem tested_rate (T : Finset (Fin n) → Pairing n d → Prop)
    (he : Even (n*d)) (hm : 2*m ≤ n) (ht : tested T m K) :
    passRate T m ((n:ℝ)^(-K)) := by
  intro S hS
  have hf (k : ℕ) : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp : 0 < uniformFunctionPairingProb n d (noInternalPairs S) := by
    rw [avoid_probability_exact S he (by rwa [hS])]
    exact div_pos (mul_pos (mul_pos (hf _) (hf _)) (by positivity)) (mul_pos (hf _) (hf _))
  exact (le_div_iff₀ hp).mp (ht S hS)

def Lemma31 : Prop :=
  ∀ᶠ d : ℕ in atTop, (∃! w, rootW d w) ∧ ∀ K : ℝ, 0 < switchRadius d K ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even (n*d) →
      0 < uniformFunctionPairingProb n d (simple n d) ∧
      ∀ w, rootW d w → ∀ m : ℕ, L d/d ≤ (m:ℝ)/n → (m:ℝ)/n ≤ (2*w-power d (-0.35))/d →
      ∀ T : Finset (Fin n) → Pairing n d → Prop, tested T m K →
        uniformFunctionPairingProb n d (fun q => ¬ twoReach T m K q) ≤ ε ∧
        uniformFunctionPairingProb n d (fun q => simple n d q ∧ ¬ twoReach T m K q) /
          uniformFunctionPairingProb n d (simple n d) ≤ ε

theorem lemma31_proved : Lemma31 := by
  filter_upwards [large_degree] with d hd
  refine ⟨rootW_unique hd.1 hd.2,fun K => ⟨by unfold switchRadius; positivity,?_⟩⟩
  intro ε hε
  obtain ⟨c,hc,hs⟩ := simplicityInput_proved d
  have hd' := hd.1
  have hL : 0 < L d := by linarith [hd.2]
  have hmin : 0 < min ε (ε*c) := lt_min hε (mul_pos hε hc)
  filter_upwards [hs,heavy_exp_small hd' hL K,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 100000000),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (4*anchorConst d/min ε (ε*c)))] with n hs' hh hn hn' he
  have hsp : c ≤ uniformFunctionPairingProb n d (simple n d) := hs' he
  have hpos := hc.trans_le hsp
  refine ⟨hpos,?_⟩
  intro w hw m hlo hhi T ht
  have hnR : 0 < (n:ℝ) := by linarith
  have hr := rate_scale hd.1 hd.2 (double_root.mp hw)
    ((div_pos hL (by positivity : (0:ℝ)<d)).trans_le hlo)
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity : (0:ℝ)<d)).mp hhi)
  have hm := density_half (Nat.cast_pos.mp hnR) hr
  have hb := two_reach_bound T hn hd' he hr (tested_rate T he hm.le ht) (hh m (by omega) hlo)
  have hh' := hb.trans ((div_le_iff₀ hnR).mpr ((div_le_iff₀ hmin).mp hn' |>.trans_eq (mul_comm _ _)))
  refine ⟨hh'.trans (min_le_left _ _),(div_le_iff₀ hpos).mpr ?_⟩
  exact (pairingProb_mono (fun _ h => h.2)).trans ((hh'.trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left hsp hε.le))

end
end Transition.Relaxed
#print axioms Transition.Relaxed.lemma31_proved
