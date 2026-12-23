import Transition.TreeCavityContraction
import Mathlib.Data.Real.Sqrt

namespace Transition.TreeField

open scoped BigOperators

noncomputable section

def moment {Ω : Type*} [Fintype Ω] (μ f g : Ω → ℝ) : ℝ :=
  ∑ x, μ x * f x * g x

theorem moment_comm {Ω : Type*} [Fintype Ω] (μ f g : Ω → ℝ) :
    moment μ f g = moment μ g f := by
  unfold moment
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem moment_sum_left {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ f : Ω → ℝ) (g : I → Ω → ℝ) (c : I → ℝ) :
    moment μ (fun x => ∑ i, c i * g i x) f = ∑ i, c i * moment μ (g i) f := by
  unfold moment
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- Bessel's inequality in a finite weighted space, for orthogonal test
functions with second moments at most one. -/
theorem moment_bessel {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ f : Ω → ℝ) (g : I → Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hg : ∀ i j, i ≠ j → moment μ (g i) (g j) = 0)
    (hg₁ : ∀ i, moment μ (g i) (g i) ≤ 1) :
    (∑ i, (moment μ (g i) f)^2) ≤ moment μ f f := by
  classical
  let c (i : I) := moment μ (g i) f
  let P (x : Ω) := ∑ i, c i * g i x
  have hPf : moment μ P f = ∑ i, (c i)^2 := by
    rw [moment_sum_left]
    exact Finset.sum_congr rfl fun i _ => (pow_two (c i)).symm
  have hPi (i : I) : moment μ P (g i) = c i * moment μ (g i) (g i) := by
    rw [moment_sum_left]
    exact Finset.sum_eq_single i (fun j _ hji => by rw [hg j i hji, mul_zero])
      (fun hi => (hi (Finset.mem_univ _)).elim)
  have hPP : moment μ P P ≤ ∑ i, (c i)^2 := by
    rw [moment_sum_left]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [moment_comm μ (g i) P, hPi, ← mul_assoc, ← pow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) (hg₁ i)
  have hs : 0 ≤ ∑ x, μ x * (f x - P x)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have he : (∑ x, μ x * (f x - P x)^2) =
      moment μ f f - 2 * moment μ P f + moment μ P P := by
    unfold moment
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he, hPf] at hs
  linarith only [hPP, hs]

/-- Normalized one-site observables satisfy a uniform second-moment bound
when their parent innovations are orthogonal and the rescaled cavity shift
is a contraction. This avoids inverting a covariance matrix. -/
theorem moment_parent_innovations {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    (μ f : Ω → ℝ) (Y : V → Ω → ℝ) (parent : V → Option V) (w s : V → ℝ) {c : ℝ}
    (hc : 0 < c) (hs : ∀ i, c ≤ s i ∧ s i ≤ 1) (hμ : ∀ x, 0 ≤ μ x)
    (hrow : ∀ j, (∑ i, if parent i = some j then (w i)^2 else 0) ≤ 99 / 100)
    (I : V → Ω → ℝ)
    (hI : ∀ i x, I i x = Y i x - match parent i with
      | none => 0
      | some j => (w i * Real.sqrt (s j) / Real.sqrt (s i)) * Y j x)
    (horth : ∀ i j, i ≠ j → moment μ (I i) (I j) = 0)
    (hvar : ∀ i, moment μ (I i) (I i) ≤ 1) :
    (c / 40000) * (∑ i, (moment μ (Y i) f)^2) ≤ moment μ f f := by
  let x (i : V) := moment μ (Y i) f
  let u (i : V) := Real.sqrt (s i) * x i
  let v (i : V) := match parent i with | none => 0 | some j => w i * u j
  have hres (i : V) : u i - v i = Real.sqrt (s i) * moment μ (I i) f := by
    cases hp : parent i with
    | none =>
      have he : I i = Y i := funext fun ω => by simp [hI, hp]
      simp [u, x, v, hp, he]
    | some j =>
      have hpos : 0 < Real.sqrt (s i) := Real.sqrt_pos.mpr (hc.trans_le (hs i).1)
      have he : moment μ (I i) f = x i - w i * Real.sqrt (s j) / Real.sqrt (s i) * x j := by
        unfold x moment
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hI, hp]
        ring
      rw [he]
      unfold u v
      simp only [hp]
      field_simp [hpos.ne']
      ring
  have hsquare (i : V) : (u i)^2 = s i * (x i)^2 := by
    simp only [u, mul_pow, Real.sq_sqrt (hc.le.trans (hs i).1)]
  have hres_sq (i : V) : (u i - v i)^2 = s i * (moment μ (I i) f)^2 := by
    rw [hres, mul_pow, Real.sq_sqrt (hc.le.trans (hs i).1)]
  have hlow : c * (∑ i, (x i)^2) ≤ ∑ i, (u i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hsquare]
    exact mul_le_mul_of_nonneg_right (hs i).1 (sq_nonneg _)
  have hhigh : (∑ i, (u i - v i)^2) ≤ ∑ i, (moment μ (I i) f)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hres_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (hs i).2
  have hmid := TreeCavity.shift_residual_lower_bound u v
    (TreeCavity.parentShift_square_bound parent w u hrow)
  calc
    _ = (1 / 40000) * (c * ∑ i, (x i)^2) := by change _ * (∑ i, (x i)^2) = _; ring
    _ ≤ _ := ((mul_le_mul_of_nonneg_left hlow (by norm_num)).trans hmid).trans
      (hhigh.trans (moment_bessel μ f I hμ horth hvar))

end

end Transition.TreeField

#print axioms Transition.TreeField.moment_bessel
#print axioms Transition.TreeField.moment_parent_innovations
