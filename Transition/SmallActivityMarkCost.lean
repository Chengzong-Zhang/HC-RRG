import Transition.SmallActivityMarkTensor
import Transition.SmallActivityMarkPicone
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)

def score (X : State G) (i : Fin n) := Angle.relative G u (birthGradient G f) f i X
def tilt (X : State G) := f X^2 * hardCore G u X
def p (θ : ℝ) (M : Finset (Fin n)) (X : State G) := mark θ (score G u f X) M
def g (θ : ℝ) (M : Finset (Fin n)) (X : State G) := f X * p G u f θ M X
def Admissible (θ : ℝ) := 0 ≤ θ ∧ ∀ X, Small θ (score G u f X)
def J := Angle.J G u (birthGradient G f) f
def Q (X : State G) := ∑ i, score G u f X i ^ 2
def A := birthEnergy G u f

theorem cost (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (hs : Admissible G u f θ) :
    (∑ M, Dir G u f (p G u f θ M)) ≤ 2*θ*J G u f := by
  unfold Dir J Angle.J mean
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,mul_left_comm (2*θ)]
  refine mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : Available G X i
  · simp only [dif_pos hi,← mul_sum]
    let Y := insertState G X i hi
    rw [mul_left_comm (2*θ)]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg (hu i).le (hf X).le) (hf Y).le)
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sub_sq_comm _ _))
      (mark_lip hs.1 (hs.2 X) (hs.2 Y))
  simp [hi]

theorem total (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) :
    mean (tilt G u f) (Q G u f) = A G u f :=
  (Angle.mean_relMass G u (birthGradient G f) f hu hf).trans (E_gradient G u f)

theorem card_mass (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (hs : Admissible G u f θ) :
    (∑ M : Finset (Fin n), (M.card : ℝ) * mean (hardCore G u) (fun X => g G u f θ M X ^ 2)) =
      θ * A G u f := by
  rw [← total G u f hu hf]
  simp only [mean,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  calc
    _ = tilt G u f X * (∑ M : Finset (Fin n), p G u f θ M X ^ 2 * M.card) := by
      rw [mul_sum]
      exact sum_congr rfl fun M _ => by unfold g tilt;ring
    _ = _ := by
      unfold p
      rw [mark_card hs.1 (hs.2 X),mul_left_comm]
      rfl

def atSet (S : Finset (Fin n)) (v : State G → ℝ) :=
  mean (tilt G u f) (fun X => (v X)^2 * ∑ i ∈ S, score G u f X i ^ 2)

def U (θ : ℝ) (S : Finset (Fin n) → Finset (Fin n)) :=
  ∑ M, atSet G u f (S M) (p G u f θ M)

def Dsum (θ : ℝ) (S : Finset (Fin n) → Finset (Fin n)) :=
  ∑ M, D G u (S M) (g G u f θ M)

theorem score_identity (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (X : State G) (i : Fin n) :
    f X ^ 2 * score G u f X i ^ 2 = u i * (birthGradient G f i X)^2 := by
  rw [score,Angle.relative,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 (hf X).ne'),Amp.scaled_sq G u _ hu]

theorem atSet_eq (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (S : Finset (Fin n))
    (v : State G → ℝ) :
    atSet G u f S v = mean (hardCore G u) (fun X =>
      ∑ i ∈ S, u i*(v X * birthGradient G f i X)^2) := by
  unfold atSet mean
  refine sum_congr rfl fun X _ => ?_
  dsimp only [tilt]
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,mul_left_comm (u i),← score_identity G u f hu hf]
  ring

theorem D_grad (hu : ∀ i, 0 < u i) (S : Finset (Fin n)) (v : State G → ℝ) :
    D G u S v = mean (hardCore G u) (fun X =>
      ∑ i ∈ S, u i*(birthGradient G v i X)^2) := by
  simp only [D,site_birth G u hu,jump,mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
end
end Transition.RandomMark
#print axioms Transition.RandomMark.cost
#print axioms Transition.RandomMark.card_mass
#print axioms Transition.RandomMark.atSet_eq