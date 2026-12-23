import Transition.SmallActivityGreenSingle
import Transition.SmallActivityGreenPseudo
import Transition.SmallActivityGreenProduct
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

def Good (G : SimpleGraph V) (d : ℕ) (a K θ : ℝ) :=
  DegreeLE G d → ∀ u : V → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
  ∀ (W : Type) (A : SimpleGraph W) (e : V → W),
    (∀ i j, G.Adj i j → A.Adj (e i) (e j)) →
      ∃ m, Certified A e m K θ ∧ BoundBy G u m

theorem good_split {d : ℕ} {a K θ : ℝ} (ha : 0 < a)
    (B C : Finset V) (s : Split G B C)
    (hB : Good (blockGraph G B) d a K θ)
    (hC : Good (blockGraph G C) d a K θ) : Good G d a K θ := by
  intro hd u hu W A e he
  obtain ⟨m,hm,h1⟩ := hB (degree_comap G _ Subtype.val_injective hd) (u ∘ Subtype.val)
    (fun i => hu (i.val)) W A (fun i => e i.val) (fun i j hij => he _ _ hij)
  obtain ⟨r,hr,h2⟩ := hC (degree_comap G _ Subtype.val_injective hd) (u ∘ Subtype.val)
    (fun i => hu (i.val)) W A (fun i => e i.val) (fun i j hij => he _ _ hij)
  exact ⟨blockSum B C m r,sum_certified A e s hm hr,
    sum_bound u s (fun i => ha.trans_le (hu i).1) h1 h2⟩

theorem uniform_pseudo {d : ℕ} {a : ℝ} (hd : 3 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (T : Type) [Fintype T] (H : SimpleGraph T), Pseudoforest H → Good H d a K θ := by
  obtain ⟨K,θ,hK,hθ,hθ',h⟩ := uniform_single hd ha ha'
  refine ⟨K,θ,hK,hθ,hθ',?_⟩
  intro T hT H hH
  exact induction_pseudo H hH (fun _ _ J => Good J d a K θ)
    (fun _ _ J hs hd' w hw => h _ J w hd' hs hw)
    (fun _ _ J B C hs hB hC => good_split J ha B C hs hB hC)

def Observable (S : Finset V) (f : State G → ℝ) :=
  (∀ X, |f X| ≤ 1) ∧ (∀ X Y, (∀ i ∈ S, i ∈ X.val ↔ i ∈ Y.val) → f X = f Y)

omit [Fintype V] in
theorem obs_control {S : Finset V} {f : State G → ℝ} (hf : Observable G S f) :
    control G (fun i => if i ∈ S then 2 else 0) f := by
  intro i X
  by_cases hi : Available G X i
  · rw [birthGradient,dif_pos hi]
    by_cases h : i ∈ S
    · simp only [if_pos h]
      exact (abs_sub _ _).trans (by linarith only [hf.1 X,hf.1 (insertState G X i hi)])
    have he : f (insertState G X i hi) = f X := by
      refine hf.2 _ _ (fun j hj => ?_)
      rw [inserted_mem,or_iff_right (show j ≠ i from fun e => h (e ▸ hj))]
    simp [he,h]
  simp only [birthGradient,dif_neg hi]
  split <;> norm_num

theorem obs_cov {S T : Finset V} {f g : State G → ℝ} (hf : Observable G S f)
    (hg : Observable G T g) {m : V → V → ℝ} (h : BoundBy G u m) :
    |cov G u f g| ≤ 4 * ∑ i ∈ S, ∑ j ∈ T, m i j := by
  refine (h _ _ _ _ (obs_control G hf) (obs_control G hg)).trans_eq ?_
  unfold bil
  rw [mul_sum]
  refine (sum_subset (subset_univ S) (fun i _ hi => by simp [hi])).symm.trans ?_
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine (sum_subset (subset_univ T) (fun j _ hj => by simp [hj])).symm.trans ?_
  exact sum_congr rfl fun j hj => by simp only [if_pos hi,if_pos hj]; ring
end
end Transition.Green
#print axioms Transition.Green.uniform_pseudo
#print axioms Transition.Green.obs_cov