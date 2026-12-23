import Transition.SmallActivityMarkCost
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)

def avg (θ : ℝ) (F : State G → Finset (Fin n) → ℝ) :=
  ∑ X, ∑ M, (tilt G u f X * (p G u f θ M X)^2) * F X M

def scoreSum (X : State G) (S : Finset (Fin n)) := ∑ i ∈ S, score G u f X i ^ 2

theorem U_eq (θ : ℝ) (S : Finset (Fin n) → Finset (Fin n)) :
    U G u f θ S = avg G u f θ (fun X M => scoreSum G u f X (S M)) := by
  simp only [U,atSet,mean,scoreSum,avg,mul_assoc]
  rw [sum_comm]

variable {F H : State G → Finset (Fin n) → ℝ}
theorem avg_mono (hu : ∀ i, 0 < u i) (θ : ℝ) (h : ∀ X M, F X M ≤ H X M) :
    avg G u f θ F ≤ avg G u f θ H :=
  sum_le_sum fun X _ => sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (h X M)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (hardCore_pos G u hu X).le) (sq_nonneg _))

theorem avg_add (θ : ℝ) (F H : State G → Finset (Fin n) → ℝ) :
    avg G u f θ (fun X M => F X M + H X M) = avg G u f θ F + avg G u f θ H := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_mul (θ : ℝ) (a : ℝ) (F : State G → Finset (Fin n) → ℝ) :
    avg G u f θ (fun X M => a * F X M) = a * avg G u f θ F := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_first (hs : Admissible G u f θ) (g : State G → ℝ) :
    avg G u f θ (fun X _ => g X) = mean (tilt G u f) g := by
  unfold avg mean
  refine sum_congr rfl fun X _ => ?_
  simp only [p,← sum_mul,← mul_sum,mark_unit hs.1 (hs.2 X),mul_one]

theorem avg_card_mul (hs : Admissible G u f θ) (g : State G → ℝ) :
    avg G u f θ (fun X M => g X * M.card) =
      θ * mean (tilt G u f) (fun X => g X * Q G u f X) := by
  rw [avg,mean,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  calc
    _ = tilt G u f X * g X * (∑ M : Finset (Fin n), mark θ (score G u f X) M^2 * M.card) := by
      rw [mul_sum]
      exact sum_congr rfl fun M _ => by unfold p;ring
    _ = _ := by rw [mark_card hs.1 (hs.2 X)];unfold Q;ring

theorem avg_card (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (hs : Admissible G u f θ) :
    avg G u f θ (fun _ M => M.card) = θ*A G u f := by
  simpa only [one_mul,total G u f hu hf] using avg_card_mul G u f hs (fun _ => 1)

theorem avg_card_Q (hs : Admissible G u f θ) :
    avg G u f θ (fun X M => Q G u f X * M.card) = θ * second G u f := by
  rw [avg_card_mul G u f hs]
  simp only [← sq]
  rfl

theorem U_mono (hu : ∀ i, 0 < u i) (θ : ℝ) {S T : Finset (Fin n) → Finset (Fin n)}
    (he : ∀ M, S M ⊆ T M) : U G u f θ S ≤ U G u f θ T := by
  rw [U_eq,U_eq]
  exact avg_mono G u f hu θ fun X M => sum_le_sum_of_subset_of_nonneg (he M)
    (fun _ _ _ => sq_nonneg _)

theorem U_range (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (hs : Admissible G u f θ)
    (S : Finset (Fin n) → Finset (Fin n)) : 0 ≤ U G u f θ S ∧ U G u f θ S ≤ A G u f := by
  rw [U_eq]
  constructor
  · exact sum_nonneg fun X _ => sum_nonneg fun M _ => mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hardCore_pos G u hu X).le) (sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _)
  rw [← total G u f hu hf,← avg_first G u f hs]
  exact avg_mono G u f hu θ fun X M => sum_le_sum_of_subset_of_nonneg (subset_univ (S M))
    (fun _ _ _ => sq_nonneg _)
end
end Transition.RandomMark
#print axioms Transition.RandomMark.avg_card_Q
#print axioms Transition.RandomMark.U_range