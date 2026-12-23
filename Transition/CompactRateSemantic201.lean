import Transition.SmallActivitySemantic12
import Transition.FixedActivitySemantic

namespace Transition
open Classical P8Hardcore Finset Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

namespace NativeRates
variable {d n : ℕ} (G : Graph n) (z : ℝ)

def pair (d : ℕ) (test : ℝ → Prop) : Prop :=
  let gap₀ := Native142.discrete G z
  0 < gap₀ ∧ ∃ t : ℕ, Native12.mixing G z (1/4) t ∧ 0 < t ∧
    test (Real.log t / ((n:ℝ)/d)) ∧ test (Real.log (1/gap₀) / ((n:ℝ)/d))

theorem pair_of {b : ℝ} {test : ℝ → Prop} (h : Rates G d b test) :
    pair G (Real.exp b) d test := by
  obtain ⟨hg,t,ht,hp,hu,hv⟩ := h
  unfold pair
  rw [Native142.discrete_eq G _ (exp_pos _)]
  exact ⟨hg,t,(Native12.mixing_iff G _ (exp_pos b) _ _).mpr ht,hp,hu,hv⟩

def compact (d : ℕ) (C : ℝ) :=
  pair G z d (fun y => |y - Real.log d * Real.log ((1+z)^2/(4*z))| ≤
    C * (1 + Real.log z * Real.log (Real.log d)))

def fixed (d : ℕ) (ε : ℝ) :=
  pair G z d (fun y => |y / Real.log d - Real.log ((1+z)^2/(4*z))| ≤ ε)

theorem fixed_of {ε C : ℝ} (hd : 0 < L d)
    (he : C * (1 + Real.log z * Real.log (L d)) ≤ ε * L d) (h : compact G z d C) :
    fixed G z d ε := by
  have f (y : ℝ) (h : |y - L d * I z| ≤ C * (1 + Real.log z * Real.log (L d))) :
      |y/L d-I z| ≤ ε := by
    rw [div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd]
    exact h.trans he
  obtain ⟨hg,t,ht,hp,hu,hv⟩ := h
  exact ⟨hg,t,ht,hp,f _ hu,f _ hv⟩

end NativeRates

/-- §20.1 with both rates on a common graph event for the continuum [1,B],
the fixed-activity coefficient, and the lower bound for every maximum start. -/
def Theorem201Semantic : Prop :=
  (∀ B : ℝ, 1 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    Native11.graphEvent d fun _ G => ∀ z : ℝ, 1 ≤ z → z ≤ B →
      NativeRates.compact G z d C) ∧
  (∀ z : ℝ, 1 < z → ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    Native11.graphEvent d fun _ G => NativeRates.fixed G z d ε) ∧
  (∀ z : ℝ, 1 < z → ∀ r : ℝ, 0 < r → r < Real.log ((1+z)^2/(4*z)) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, Native11.graphEvent d fun n G =>
      ∀ X : State G, (∀ Y : State G, Y.val.card ≤ X.val.card) →
        1 - Real.exp (-c*((n:ℝ)/d)*Real.log d) ≤
          Native12.distance G z ⌈Real.exp (r*((n:ℝ)/d)*Real.log d)⌉₊ X)

theorem theorem201_semantic_of (root : Theorem201) : Theorem201Semantic := by
  have hh (B : ℝ) (hB : 1 < B) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      WithHighProbabilityDegree d fun _ G => ∀ z : ℝ, 1 ≤ z → z ≤ B →
        NativeRates.compact G z d C := by
    obtain ⟨C,hC,h⟩ := root.1 B hB
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with d hd
    intro η hη
    obtain ⟨M,hM⟩ := hd η hη
    refine ⟨M,fun n hn he hdn => (hM n hn he hdn).trans (prob_mono ?_)⟩
    intro G hG z hz hz'
    have hp := NativeRates.pair_of G (hG z hz hz')
    rw [exp_log (zero_lt_one.trans_le hz)] at hp
    exact hp
  refine ⟨fun B hB => ?_,fun z hz ε hε => ?_,fun z hz r hr hi => ?_⟩
  · obtain ⟨C,hC,h⟩ := hh B hB
    exact ⟨C,hC,h.mono fun _ hd => Native11.graphEvent_of hd⟩
  · obtain ⟨C,_,h⟩ := hh z hz
    filter_upwards [h,fixed_error C (Real.log z) hε,
      geom_log.eventually (eventually_gt_atTop 0)] with d hd he hl
    exact Native11.graphEvent_mono hd fun _ G hG =>
      NativeRates.fixed_of G z hl he (hG z hz.le le_rfl)
  obtain ⟨c,hc,h⟩ := root.2 z hz r hr hi
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with d hd
  refine Native11.graphEvent_mono hd ?_
  intro n G hG X hX
  rw [Native12.distance_eq G z (zero_lt_one.trans hz)]
  exact hG X hX

end
end Transition

#print axioms Transition.theorem201_semantic_of
