import Transition.SmallActivityDot
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

def active : Finset ℤ := univ.biUnion fun i => univ.biUnion fun X =>
  pair (index W (weightedField G u g i X))

def band (k : ℤ) : Field G := fun i X => g i X * coeff W (weightedField G u g i X) k

theorem active_contains (i : Fin n) (X : State G) :
    pair (index W (weightedField G u g i X)) ⊆ active G u g W := by
  intro k hk
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨X,mem_univ _,hk⟩⟩

theorem active_all {k : ℤ} (hk : k ∉ active G u g W) : band G u g W k = 0 := by
  ext i X
  exact mul_eq_zero_of_right _ (outside_pair _ (fun h => hk (active_contains G u g W i X h)))

theorem band_legal (hg : Legal G g) (k : ℤ) : Legal G (band G u g W k) := by
  intro i X h
  simp [band,hg i X h]

theorem band_weighted (k : ℤ) (i : Fin n) (X : State G) :
    weightedField G u (band G u g W k) i X =
      weightedField G u g i X * coeff W (weightedField G u g i X) k := by
  simp only [weightedField,band,mul_assoc]

theorem band_sq (i : Fin n) (X : State G) :
    ∑ k ∈ active G u g W, (band G u g W k i X)^2 = (g i X)^2 := by
  simp only [band,coeff,mul_pow,← mul_sum,unit _ (active_contains G u g W i X),mul_one]

theorem band_E :
    ∑ k ∈ active G u g W, E G u (band G u g W k) = E G u g := by
  unfold E
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum,band_sq]

theorem field_level (hw : 0 < W) (hu : ∀ i, 0 < u i) {k : ℤ} {i : Fin n} {X : State G}
    (h : band G u g W k i X ≠ 0) :
    level W k ^ 2 ≤ u i * (g i X)^2 ∧ u i * (g i X)^2 ≤ exp (4*W) * level W k ^ 2 := by
  have hg : g i X ≠ 0 := left_ne_zero_of_mul h
  have hx : weightedField G u g i X ≠ 0 := mul_ne_zero (sqrt_pos.mpr (hu i)).ne' hg
  simpa only [weightedField,mul_pow,sq_sqrt (hu i).le] using
    level_bound hw hx (k:=k) (right_ne_zero_of_mul h)

theorem scaled_sq (hu : ∀ i, 0 < u i) (i : Fin n) (X : State G) :
    weightedField G u g i X ^ 2 = u i * (g i X)^2 := by
  rw [weightedField,mul_pow,sq_sqrt (hu i).le]

theorem scaled_prod (hu : ∀ i, 0 < u i) (i j : Fin n) (X : State G) :
    u i * u j * (g i X * g j X) = (√(u i) * √(u j)) *
      (weightedField G u g i X * weightedField G u g j X) := by
  simp only [weightedField]
  rw [show √(u i) * √(u j) * (√(u i) * g i X * (√(u j) * g j X)) =
    (√(u i))^2 * (√(u j))^2 * (g i X * g j X) by ring,
    sq_sqrt (hu i).le,sq_sqrt (hu j).le]

theorem root_weight (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) (i j : Fin n) :
    √(u i)*√(u j) ≤ 1.05 := by
  have h := sq_nonneg (√(u i)-√(u j))
  rw [sub_sq,sq_sqrt (hu i).le,sq_sqrt (hu j).le] at h
  linarith [hu' i,hu' j]

theorem band_adj (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (i j : Fin n) (X : State G) :
    (∑ k ∈ active G u g W, u i * u j * (band G u g W k i X * band G u g W k j X)) ≤
    u i * u j * (g i X * g j X) +
      1.05 * penalty W * (u i * (g i X)^2 + u j * (g j X)^2) := by
  simp only [scaled_prod G u _ hu,band_weighted,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (dot_bound (active_contains G u g W i X)
      (active_contains G u g W j X)) (by positivity)).trans ?_
  rw [mul_add,scaled_sq G u g hu,scaled_sq G u g hu]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc]
  have hi := hu i
  have hj := hu j
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (root_weight u hu hu' i j) hp) (by positivity)
end
end Transition.Amp
#print axioms Transition.Amp.band_adj
#print axioms Transition.Amp.band_E
