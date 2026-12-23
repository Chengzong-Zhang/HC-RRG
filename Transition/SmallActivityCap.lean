import Transition.SmallActivityExpected
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

def cap (W : ℝ) (k : ℤ) := exp (4*W) * (level W k)^2
def support (X : State G) := univ.filter (fun i => g i X ≠ 0)
def Supported (B : ℝ) := ∀ X, ((support G g X).card:ℝ) ≤ B

theorem band_cap (hw : 0 < W) (hu : ∀ i, 0 < u i) (k : ℤ) (X : State G) (i : Fin n) :
    mass G u (band G u g W k) X i ≤ cap W k := by
  by_cases h : band G u g W k i X = 0
  · rw [mass,h,sq,zero_mul,mul_zero]
    unfold cap
    positivity
  refine le_trans ?_ (field_level G u g W hw hu h).2
  have hk : k ∈ active G u g W := by
    by_contra hh
    exact h (by rw [active_all G u g W hh]; rfl)
  rw [← band_sq G u g W i X]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun l _ => sq_nonneg (band G u g W l i X)) hk) (hu i).le

theorem support_CAP (hw : 0 < W) (hu : ∀ i, 0 < u i) (k : ℤ) (X : State G)
    {B : ℝ} (hb : Supported G g B) : Q G u (band G u g W k) X ≤ B * cap W k := by
  unfold Q
  rw [← sum_subset (subset_univ (support G g X))]
  · exact (sum_le_sum (fun i _ => band_cap G u g W hw hu k X i)).trans
      (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hb X) (by unfold cap; positivity))
  intro i _ hi
  have h : g i X = 0 := by simpa [support] using hi
  simp [mass,band,h]
end
end Transition.Amp
#print axioms Transition.Amp.support_CAP
