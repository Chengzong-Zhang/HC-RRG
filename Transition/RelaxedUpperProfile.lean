import Transition.RelaxedUpper
import Transition.RelaxedUpperWeight
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {s δ β ε E : ℝ}

def UpperProfile (G : Graph n) (σ : Bool) (d : ℕ) (s δ β E : ℝ) :=
  ∀ S : State G, S.val.card = ⌊(s-δ)*N n d⌋₊ →
    ∀ z : ℝ, 1 ≤ z → z ≤ exp β → ∀ j : ℕ, (j:ℝ) ≤ N n d →
      W G S σ j z ≤ exp (N n d*(layerProfile d s (if σ then 1 else 0)
        (j/N n d) (Real.log z) + E))

theorem full_upper {G : Graph n} {σ : Bool}
    (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hr : Ready n d ε ε) (he : power d (-(2/3)) ≤ ε) (hδ : 0 ≤ δ) (hu : δ ≤ ε)
    (hint : 6*(L d)^2/d ≤ power d (-(2/3)))
    (h : UpperLayers G σ d s δ β E) :
    UpperProfile G σ d s δ β (E+3*ε) := by
  intro S hm z hz hβ j hj
  have hp : 0 < z := by linarith
  have h1 : 1 ≤ N n d*ε := (small_errors hd hr hj).1
  have ht := W_upper hr.1 hd hs.1.le h1 hδ hu ((mesh_error hd hL hs hint).trans he) h S hm
    (Real.log_nonneg hz) ((Real.log_le_iff_le_exp hp).mpr hβ) hj
  rw [Real.exp_log hp,add_assoc _ E (3*ε)] at ht
  exact ht

def ProfileUpper41 : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
  ∀ s, Scale d s → ∀ σ : Bool, UpperProfile G σ d s (power d (-0.33))
      (Real.log 1.05) (5*power d (-0.302))

def ProfileUpper52 : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
  ∀ s, Scale d s → ∀ β, ∀ σ : Bool, (if σ then Turn d s β else RelaxTurn d s β) →
    UpperProfile G σ d s (focus d σ) (β+power d (-0.1)) (8*zeta d)

theorem profile41_upper_proved : ProfileUpper41 := by
  filter_upwards [large_degree,coarse_upper_proved,budget_eventually (by norm_num : (0:ℝ)<6)]
    with d hd he hb
  refine whp_upgrade he ?_
  have hd' := hd.1
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hp : 0 < power d (-0.302) := by unfold power; positivity
  filter_upwards [ready_eventually hd.1 hp hp] with n hn G hg s hs σ
  rw [show 5*power d (-0.302) = 2*power d (-0.302)+3*power d (-0.302) by ring]
  exact full_upper hd.1 hd.2 hs hn (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
    (by unfold power; positivity) (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) hb (hg s hs σ)

theorem profile52_upper_proved : ProfileUpper52 := by
  filter_upwards [large_degree,fine_upper_proved,budget_eventually (by norm_num : (0:ℝ)<6)]
    with d hd he hb
  refine whp_upgrade he ?_
  have hd' := hd.1
  have hl : 0 < L d := by linarith [hd.2]
  have hp : 0 < zeta d := by unfold zeta; positivity
  have h1 : zeta d/L d ≤ zeta d := div_le_self hp.le (by linarith [hd.2])
  have h2 := (fine_order hd.1 hd.2).trans h1
  filter_upwards [ready_eventually hd.1 hp hp] with n hn G hg s hs β σ ht
  rw [show 8*zeta d = 5*zeta d+3*zeta d by ring]
  exact full_upper hd.1 hd.2 hs hn h2
    (by unfold focus; split <;> simp only [power,zeta] <;> positivity)
    (by unfold focus; split; exact h2; exact h1) hb (hg s hs β σ ht)
end
end Transition.Relaxed
