import Transition.RelaxedLemma31
import Transition.RelaxedAnchorTruncate
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {d n : ℕ} {s : ℝ}

theorem separated_whp (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (m b : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop,
      L d/d ≤ (m n:ℝ)/n ∧ (m n:ℝ)/n ≤ (s-power d (-0.35))/d ∧
      (b n:ℝ)+4*(switchRadius d 0 * Real.sqrt ((n:ℝ)*Real.log n)) ≤ m n ∧
      40*((m n:ℝ)/n)^2*n < b n) :
    WithHighProbabilityDegree d (fun n G => separated G (b n)) := by
  let bad := fun n (q : Transition.Pairing n d) =>
    ¬ ((b n:ℝ)+4*(switchRadius d 0 * Real.sqrt ((n:ℝ)*Real.log n)) ≤ m n ∧
        40*((m n:ℝ)/n)^2*n < b n ∧ twoReach (fun _ _ => True) (m n) 0 q)
  apply function_pairing_whp d _ bad
  · intro n q hq hb
    exact hq (trim_both q hb.2.2 hb.1 hb.2.1)
  intro ε hε
  have hL : 0 < L d := by linarith
  filter_upwards [h,heavy_exp_small hd hL 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 100000000),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (4*anchorConst d/ε))] with n hh hsmall hn hε' he
  have hn' : 0 < (n:ℝ) := by linarith
  have hr := rate_scale hd hl hs ((div_pos hL (by positivity : (0:ℝ)<d)).trans_le hh.1)
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity : (0:ℝ)<d)).mp hh.2.1)
  have hm := density_half (Nat.cast_pos.mp hn') hr
  have ht : passRate (n:=n) (d:=d) (fun _ _ => True) (m n) ((n:ℝ)^(-(0:ℝ))) := by
    intro S _
    simp only [neg_zero,Real.rpow_zero,one_mul]
    exact pairingProb_mono (fun p hp => ⟨hp,trivial⟩)
  have hu := two_reach_bound _ hn hd he hr ht (hsmall _ (by omega) hh.1)
  have h₁ := pairingProb_mono (test:=bad n) (test':=fun q => ¬ twoReach (fun _ _ => True) (m n) 0 q)
    (fun _ hq ht => hq ⟨hh.2.2.1,hh.2.2.2,ht⟩)
  exact h₁.trans (hu.trans ((div_le_iff₀ hn').mpr
    (((div_le_iff₀ hε).mp hε').trans_eq (mul_comm _ _))))

end
end Transition.Relaxed
