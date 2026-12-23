import Transition.FastCompactRegular
import Transition.SmallActivitySemantic91

namespace Transition
open P8Hardcore Finset Real Local Filter
noncomputable section
open Classical
set_option maxHeartbeats 900000

namespace Native142

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ)

/-- Erase a uniformly selected site, then sample its conditional Gibbs law. -/
def clock (X Y : State G) :=
  (∑ i : V, if eraseState G X i = eraseState G Y i then
    Native91.law G (fun _ => z) Y /
      ∑ W ∈ univ.filter (fun W => eraseState G W i = eraseState G X i),
        Native91.law G (fun _ => z) W
    else 0) / (Fintype.card V:ℝ)

theorem clock_eq (hz : 0 < z) : clock G z = heatBath G z := by
  funext X Y
  unfold clock heatBath
  refine congrArg (· / (Fintype.card V:ℝ)) (sum_congr rfl fun i _ => ?_)
  rw [if_neg hz.ne',siteKernel,siteFiber]
  simp only [mem_filter,mem_univ,true_and]
  by_cases he : eraseState G X i = eraseState G Y i
  · rw [if_pos he,if_pos he.symm]
    rfl
  rw [if_neg he,if_neg (Ne.symm he)]

end

variable {n : ℕ} (G : Graph n) (z : ℝ)

/-- Rayleigh infimum for the single-update discrete clock. -/
def discrete :=
  let mu := Native91.law G (fun _ => z)
  sInf {r : ℝ | ∃ f : State G → ℝ,
    let m := ∑ X, mu X * f X
    let v := ∑ X, mu X * (f X - m)^2
    0 < v ∧ r = (∑ X, mu X * (f X * (f X - ∑ Y, clock G z X Y * f Y))) / v}

theorem discrete_eq (hz : 0 < z) : discrete G z = gap G z := by
  unfold discrete
  rw [clock_eq G z hz]
  rfl

def simultaneous (d : ℕ) (c : ℝ) :=
  ∀ s b₁ : ℝ, Scale d s → Turn d s b₁ →
    ∀ z : ℝ, 1/(2*(d:ℝ)) ≤ z → z ≤ Real.exp (b₁-(d:ℝ)^(-0.24:ℝ)) →
      (∀ g : Fin n → State G → ℝ,
        c * Native91.energy G (fun _ => z) g ≤ Native91.quadratic G (fun _ => z) g) ∧
      c / ((1 + 1.05) * (n:ℝ)) ≤ discrete G z

theorem simultaneous_of {d : ℕ} (hd : 0 < d) {c : ℝ}
    (h : ∀ s b₁, Scale d s → Turn d s b₁ →
      Bridge.UniformK (Bridge.FastFamily d b₁) c n G ∧
      ∀ z, Bridge.FastFamily d b₁ n G z → c / ((1 + 1.05) * n) ≤ gap G z) :
    simultaneous G d c := by
  intro s b₁ hs hb z hl hu
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  have hw : Bridge.FastFamily d b₁ n G z := by
    refine ⟨hl,hu.trans ?_,hu⟩
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 1.05)]
    exact (sub_le_self _ (by positivity)).trans hb.2.1.le
  obtain ⟨hk,hgap⟩ := h s b₁ hs hb
  rw [discrete_eq G z hz]
  refine ⟨fun g => ?_,hgap z hw⟩
  rw [Native91.energy_eq,Native91.quadratic_eq]
  exact hk z hw _ (fun _ _ h => if_neg h)

end Native142

/-- Frozen §14.2. The graph count is taken before the quantifiers over the
whole closed window and over all real forms. Their values off legal edges
are arbitrary and are ignored in both explicit sums. -/
def Theorem142Semantic : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, ∀ n ≥ M, Even (n*d) → d < n →
    1 - ε ≤ ((univ.filter fun G : RegularGraph d n =>
      Native142.simultaneous G.val d c).card : ℝ) / Fintype.card (RegularGraph d n)

theorem theorem142_semantic_of (root : Bridge.FastCoercivity) : Theorem142Semantic := by
  filter_upwards [root,eventually_gt_atTop (0:ℕ)] with d hh hd
  obtain ⟨c,hc,h⟩ := hh
  refine ⟨c,hc,fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := h ε hε
  refine ⟨M,fun n hn he hdn => (hM n hn he hdn).trans ?_⟩
  exact prob_mono (B:=fun G => Native142.simultaneous G d c)
    (fun G hG => Native142.simultaneous_of G hd hG)

theorem theorem142_semantic_of_no_badLimit (h : ∀ᶠ d in atTop, ¬ Table.BadLimit d) :
    Theorem142Semantic :=
  theorem142_semantic_of (theorem142_of_no_badLimit h)

end
end Transition

#print axioms Transition.theorem142_semantic_of
#print axioms Transition.theorem142_semantic_of_no_badLimit
