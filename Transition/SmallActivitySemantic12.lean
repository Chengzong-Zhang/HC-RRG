import Transition.SmallActivitySemantic142
import Transition.RelaxedNative51
import Transition.Literal

namespace Transition
open Classical P8Hardcore Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000

namespace Native12
variable {n : ℕ} (G : Graph n) (z : ℝ)

/-- Literal Gibbs law and the independently specified uniform-site resampling
matrix. TV is the finite sum for the iterated one-step distribution from X. -/
def distance (t : ℕ) (X : State G) :=
  Relaxed.Native51.tv (Native142.clock G z) (literalMass G z) t X

def mixing (ε : ℝ) (t : ℕ) :=
  (∀ X : State G, distance G z t X ≤ ε) ∧
  ∀ u : ℕ, u < t → ∃ X : State G, ε < distance G z u X

theorem distance_eq (hz : 0 < z) (t : ℕ) (X : State G) :
    distance G z t X = distAt G z t X := by
  rw [distance,Native142.clock_eq G z hz,literal_law]
  rfl

theorem mixing_iff (hz : 0 < z) (ε : ℝ) (t : ℕ) :
    mixing G z ε t ↔ First G z ε t := by
  simp only [mixing,distance_eq G z hz,First,Hit,distAt,not_forall,not_le]

def functional {V : Type} [Fintype V] (H : SimpleGraph V) (wght₀ A : ℝ) : Prop :=
  ∀ f : State H → ℝ,
    let w := literalMass H wght₀
    let m := ∑ X, w X * (f X)^2
    let energy := ∑ X, w X * ∑ i, if hi : Available H X i then
      wght₀ * (f (insertState H X i hi) - f X)^2 else 0
    (∑ X, w X * (f X ^ 2 * Real.log (f X ^ 2))) - m * Real.log m ≤ A * energy

theorem functional_of {A : ℝ}
    (h : ∀ f, entropySq G z f ≤ A * birthEnergy G (fun _ => z) f) :
    functional G z A := by
  unfold functional
  rw [literal_law]
  intro f
  have hh := h f
  rw [Small.entropy_bridge G z f] at hh
  exact hh

def simultaneous (d : ℕ) (a A : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 →
    ∀ b₁ : ℝ, Relaxed.Native51.critical d s 1 b₁ →
    ∀ b : ℝ, b ≤ b₁ - (d:ℝ)^(-0.24:ℝ) →
      let wght₀ := exp b
      (∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ t : ℕ, mixing G wght₀ ε t ∧
        a*n*Real.log (n/ε) ≤ t ∧ (t:ℝ) ≤ A*n*Real.log (n/ε)) ∧
      a/n ≤ Native142.discrete G wght₀ ∧ Native142.discrete G wght₀ ≤ A/n ∧
      (1/(2*(d:ℝ)) ≤ wght₀ → functional G wght₀ A)

theorem simultaneous_of {d : ℕ} {a A : ℝ}
    (h : ∀ s b₁, Scale d s → Turn d s b₁ → FastWindow G d b₁ a A) :
    simultaneous G d a A := by
  intro s hs he b₁ hb b hu
  obtain ⟨ht,hg,hg',hl⟩ := h s b₁ ⟨hs,he⟩ (Relaxed.Native51.critical_one.mp hb) b hu
  dsimp only
  rw [Native142.discrete_eq G _ (exp_pos b)]
  refine ⟨fun ε hε hε' => ?_,hg,hg',fun hwght => functional_of G _ (hl hwght)⟩
  obtain ⟨t,hfirst,hlo,hhi⟩ := ht ε hε hε'
  exact ⟨t,(mixing_iff G _ (exp_pos b) _ _).mpr hfirst,hlo,hhi⟩

end Native12

/-- Frozen §1.2. Constants and graph choice precede activity and precision.
The lower activity cutoff applies only to the logarithmic Sobolev inequality. -/
def Theorem12Semantic : Prop :=
  ∀ᶠ d : ℕ in atTop,
    (∃! s : ℝ, 0 < s ∧ Real.log (exp 1*d/s) = s/2) ∧
    (∀ s : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 →
      ∃! b₁ : ℝ, Relaxed.Native51.critical d s 1 b₁) ∧
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ η : ℝ, 0 < η →
      ∃ M : ℕ, ∀ n ≥ M, Even (n*d) → d < n →
        1 - η ≤ ((univ.filter fun G : RegularGraph d n =>
          Native12.simultaneous G.val d a A).card : ℝ) / Fintype.card (RegularGraph d n)

theorem theorem12_semantic_of (root : Theorem12) : Theorem12Semantic := by
  filter_upwards [root.1,root.2] with d hh hc
  obtain ⟨a,A,ha,hA,h⟩ := hc
  refine ⟨hh.1,fun s hs he => ?_,a,A,ha,hA,fun η hη => ?_⟩
  · simpa only [Relaxed.Native51.critical_one] using hh.2 s ⟨hs,he⟩
  obtain ⟨M,hM⟩ := h η hη
  refine ⟨M,fun n hn he hdn => (hM n hn he hdn).trans ?_⟩
  exact prob_mono (B:=fun G => Native12.simultaneous G d a A)
    (fun G hG => Native12.simultaneous_of G hG)

theorem theorem12_semantic_of_no_badLimit (h : ∀ᶠ d in atTop, ¬ Table.BadLimit d) :
    Theorem12Semantic :=
  theorem12_semantic_of (theorem12_of_no_badLimit h)

end
end Transition

#print axioms Transition.theorem12_semantic_of
#print axioms Transition.theorem12_semantic_of_no_badLimit
