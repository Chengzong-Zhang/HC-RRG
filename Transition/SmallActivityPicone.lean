import Transition.SmallActivityTrueGrad
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)

def Equation := ∀ X, negativeGenerator G u f X = t X * f X

def V (h : State G → ℝ) := mean (hardCore G u) (fun X => t X * (h X)^2)
def Dir (v : State G → ℝ) := mean (hardCore G u) fun X =>
  ∑ j, if hj : Available G X j then
    u j * f X * f (insertState G X j hj) * (v (insertState G X j hj) - v X)^2 else 0

theorem euler_of_log {α : ℝ} (h : ∀ X, 0 < f X ∧
    negativeGenerator G u f X / f X = α * log (f X ^ 2)) :
    Equation G u f (fun X => α * log (f X ^ 2)) :=
  fun X => (div_eq_iff (h X).1.ne').mp (h X).2

theorem picone (hu : ∀ i, 0 < u i) (ht : Equation G u f t) (v : State G → ℝ) :
    birthEnergy G u (fun X => f X * v X) - V G u t (fun X => f X * v X) =
      Dir G u f v := by
  have hp : V G u t (fun X => f X * v X) = birthBilinear G u (fun X => f X * (v X)^2) f := by
    rw [V,Amp.mean_idx,← generator_integration_by_parts G u hu]
    unfold mean
    refine sum_congr rfl fun X _ => ?_
    dsimp only
    rw [ht X]
    ring
  rw [hp,Dir,Amp.mean_idx]
  unfold birthEnergy birthBilinear mean
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [← mul_sub,← sum_sub_distrib]
  apply congrArg (hardCore G u X * ·)
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : Available G X i <;> simp [hi] <;> ring

theorem picone_lower (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ht : Equation G u f t) (h : State G → ℝ) : V G u t h ≤ birthEnergy G u h := by
  have hp := picone G u f t hu ht (fun X => h X / f X)
  rw [show (fun X => f X * (h X / f X)) = h from funext fun X => mul_div_cancel₀ _ (hf X).ne'] at hp
  rw [← sub_nonneg,hp]
  unfold Dir mean
  refine sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le ?_
  dsimp only
  refine sum_nonneg fun i _ => ?_
  split
  next hi => exact mul_nonneg (mul_nonneg (mul_nonneg (hu i).le (hf X).le) (hf _).le) (sq_nonneg _)
  exact le_rfl

theorem bochnerV {V : Type} [Fintype V] (J : SimpleGraph V) (v : V → ℝ)
    (r : State J → ℝ) (hv : ∀ i, 0 < v i) :
    K J v (birthGradient J r) = birthBilinear J v (negativeGenerator J v r) r := by
  rw [← generator_integration_by_parts J v hv]
  have he := bochner_identity J v hv r
  unfold normSq at he
  simp only [← sq]
  rw [he,K]
  unfold fieldSum
  have hswap (q : State J → V → V → ℝ) :
      (∑ i, ∑ j, ∑ X, hardCore J v X * q X i j) =
        ∑ X, hardCore J v X * ∑ i, ∑ j, q X i j := by
    simp only [mul_sum]
    symm
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hswap (polar J v (birthGradient J r) (birthGradient J r))]
  unfold diagonalBirthEnergy secondDifferenceEnergy adjacentBirthEnergy
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [← mul_add,← mul_add]
  apply congrArg (hardCore J v X * ·)
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hdiag : (1+v i)*v i*(birthGradient J r i X)^2 =
      ∑ j, if i = j then (1+v i)*v i*(birthGradient J r i X)^2 else 0 := by simp
  rw [hdiag,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp [polar,sq]
  by_cases ha : J.Adj i j <;> simp [polar,he,ha,sq]

theorem bochner (hu : ∀ i, 0 < u i) :
    K G u (birthGradient G f) = birthBilinear G u (negativeGenerator G u f) f :=
  bochnerV G u f hu
end
end Transition.Relative
#print axioms Transition.Relative.picone
#print axioms Transition.Relative.bochner
