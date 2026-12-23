import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

namespace Transition
open Real Filter
open scoped Topology
noncomputable section
variable {S : Type} [Fintype S]

def tilt (m w : S → ℝ) (b : ℝ) := ∑ x, Real.exp (b*m x)*w x
def occ (m w : S → ℝ) (b : ℝ) :=
  (∑ x, Real.exp (b*m x)*w x*m x) / tilt m w b

theorem tilt_deriv (m w : S → ℝ) (b : ℝ) :
    HasDerivAt (tilt m w) (∑ x, Real.exp (b*m x)*w x*m x) b := by
  unfold tilt
  apply HasDerivAt.sum
  intro x _
  have a := (((hasDerivAt_id' b).mul_const (m x)).exp).mul_const (w x)
  simp only [one_mul] at a
  convert a using 1
  ring

theorem log_tilt (m w : S → ℝ) (b : ℝ) (hp : 0 < tilt m w b) :
    HasDerivAt (fun y => Real.log (tilt m w y)) (occ m w b) b :=
  (tilt_deriv m w b).log hp.ne'

/-- Numerator is the weighted variance after optimizing over the constant.
At a centered witness the square of the unnormalized first moment
has zero derivative. The denominator carries the extra birth factor. -/
def trial (m f energy : S → ℝ) (b : ℝ) :=
  Real.log (tilt m (fun x => (f x)^2) b - (tilt m f b)^2 / tilt m (fun _ => 1) b)
    - (b + Real.log (tilt m energy b))

theorem trial_deriv (m f energy : S → ℝ) (b : ℝ)
    (hz : 0 < tilt m (fun _ => 1) b) (hc : tilt m f b = 0)
    (hf : 0 < tilt m (fun x => (f x)^2) b) (hg : 0 < tilt m energy b) :
    HasDerivAt (trial m f energy)
      (occ m (fun x => (f x)^2) b - occ m energy b - 1) b := by
  have a := ((tilt_deriv m f b).pow 2).div (tilt_deriv m (fun _ => 1) b) hz.ne'
  norm_num [hc] at a
  have h := (tilt_deriv m (fun x => (f x)^2) b).sub a
  have h' := h.log (by simpa only [hc, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div, sub_zero] using hf.ne')
  simp only [hc, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, sub_zero] at h'
  have k := h'.sub ((hasDerivAt_id' b).add (log_tilt m energy b hg))
  unfold trial occ
  unfold occ at k
  convert k using 1
  ring

/-- The touching argument uses no derivative of the maximizing eigenvector.
F is log inverse generator gap. Applies separately to every active trial. -/
theorem derivative_sandwich (m f energy : S → ℝ) (F : ℝ → ℝ) (b D : ℝ)
    (hz : 0 < tilt m (fun _ => 1) b) (hc : tilt m f b = 0)
    (hf : 0 < tilt m (fun x => (f x)^2) b) (hg : 0 < tilt m energy b)
    (contact : F b = trial m f energy b)
    (major : ∀ᶠ y in 𝓝 b, trial m f energy y ≤ F y)
    (der : HasDerivAt F D b) :
    D = occ m (fun x => (f x)^2) b - occ m energy b - 1 := by
  have loc : IsLocalMin (fun y => F y - trial m f energy y) b := by
    filter_upwards [major] with y hy
    change F b - trial m f energy b ≤ F y - trial m f energy y
    rw [contact, sub_self]
    exact sub_nonneg.mpr hy
  exact sub_eq_zero.mp (loc.hasDerivAt_eq_zero (der.sub (trial_deriv m f energy b hz hc hf hg)))

end
end Transition
