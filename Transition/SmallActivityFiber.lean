import Transition.SmallActivityLSI
import Transition.Inputs
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {n : ℕ} (G : Graph n) (μ : State G → ℝ) (B : Finset (Fin n))

def fiberK (X Y : State G) :=
  if Y ∈ extFiber G B X then μ Y / ∑ Z ∈ extFiber G B X, μ Z else 0

theorem fiber_kernel (hμ : ∀ X, 0 < μ X) : IsKernel (fiberK G μ B) := by
  constructor
  · intro X Y
    unfold fiberK
    split
    · exact div_nonneg (hμ Y).le (sum_nonneg fun Z _ => (hμ Z).le)
    · rfl
  · intro X
    have hmem : X ∈ extFiber G B X := by simp [extFiber]
    have hpos : 0 < ∑ Y ∈ extFiber G B X, μ Y :=
      (hμ X).trans_le (single_le_sum (fun Y _ => (hμ Y).le) hmem)
    simp only [fiberK,← sum_filter,filter_univ_mem,← sum_div]
    exact div_self hpos.ne'

theorem fiber_reversible : IsReversible μ (fiberK G μ B) := by
  intro X Y
  by_cases h : Y.val \ B = X.val \ B
  · have hYX : Y ∈ extFiber G B X := by simp [extFiber,h]
    have hXY : X ∈ extFiber G B Y := by simp [extFiber,h]
    have hf : extFiber G B Y = extFiber G B X := by simp [extFiber,h]
    rw [fiberK,if_pos hYX,fiberK,if_pos hXY,hf]
    rw [← mul_div_assoc,← mul_div_assoc,mul_comm (μ X)]
  · simp [fiberK,extFiber,h,Ne.symm h]

theorem fiber_cond (f : State G → ℝ) :
    step (fiberK G μ B) (fun X => (f X)^2) = condSq G μ f B := by
  funext X
  unfold step fiberK condSq
  simp only [ite_mul,zero_mul,div_mul_eq_mul_div,← sum_filter,filter_univ_mem,sum_div]

theorem fiber_ext {A : Finset (Fin n)} (ha : A ⊆ B)
    {X Y : State G} (h : X.val \ A = Y.val \ A) : X.val \ B = Y.val \ B := by
  ext i
  by_cases hi : i ∈ B
  · simp [hi]
  have h' : i ∉ A := fun hh => hi (ha hh)
  simpa [hi,h'] using (show i ∈ X.val \ A ↔ i ∈ Y.val \ A by rw [h])

theorem fiber_restrict (X : State G) {A : Finset (Fin n)} (ha : A ⊆ B) :
    IsReversible (fiberK G μ B X) (fiberK G μ A) := by
  intro Y Z
  by_cases he : Y.val \ A = Z.val \ A
  · have he' := fiber_ext G B ha he
    have iffYZ : Y ∈ extFiber G B X ↔ Z ∈ extFiber G B X := by simp [extFiber,he']
    by_cases hz : Z ∈ extFiber G B X
    · conv_rhs => rw [fiberK,if_pos hz]
      rw [fiberK,if_pos (iffYZ.mpr hz),div_mul_eq_mul_div,
        div_mul_eq_mul_div,fiber_reversible G μ A Y Z]
    · conv_rhs => rw [fiberK,if_neg hz]
      rw [fiberK,if_neg (mt iffYZ.mp hz),zero_mul,zero_mul]
  · have hy : Y ∉ extFiber G A Z := by simp [extFiber,he]
    have hz : Z ∉ extFiber G A Y := by simp [extFiber,Ne.symm he]
    conv_lhs => rhs; rw [fiberK,if_neg hz]
    conv_rhs => rhs; rw [fiberK,if_neg hy]
    rw [mul_zero,mul_zero]

theorem fiber_tower (hμ : ∀ X, 0 < μ X) {A : Finset (Fin n)} (ha : A ⊆ B)
    (f : State G → ℝ) : step (fiberK G μ B) (condSq G μ f A) = condSq G μ f B := by
  rw [← fiber_cond G μ A,← fiber_cond G μ B]
  funext X
  exact mean_step (fiber_kernel G μ A hμ) (fiber_restrict G μ B X ha) _

theorem fiber_entropy (hμ : ∀ X, 0 < μ X) (f : State G → ℝ) :
    mean μ (fun X => phiEnt (fiberK G μ B X) f) =
      phiEnt μ f - phiEnt μ (step (fiberK G μ B) f) :=
  Small.localEntropy_drop (fiber_kernel G μ B hμ) (fiber_reversible G μ B) f

theorem fiber_loss (hμ : ∀ X, 0 < μ X) (f : State G → ℝ) :
    blockLoss G μ f B = mean μ (fun X => phiEnt (fiberK G μ B X) (fun Y => (f Y)^2)) := by
  rw [fiber_entropy G μ B hμ,fiber_cond,blockLoss]

theorem fiber_loss_sub (hμ : ∀ X, 0 < μ X) {A : Finset (Fin n)} (ha : A ⊆ B)
    (f : State G → ℝ) :
    blockLoss G μ f B - blockLoss G μ f A =
      mean μ (fun X => phiEnt (fiberK G μ B X) (condSq G μ f A)) := by
  rw [fiber_entropy G μ B hμ,fiber_tower G μ B hμ ha,blockLoss,blockLoss]
  ring

end
end Transition.Local
#print axioms Transition.Local.fiber_loss_sub
