import Transition.SmallActivityLarge
namespace Transition.Trunc
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : ℕ)

def hAt (i j : Fin n) (X : State G) :=
  if Close G R i j then diffTerm G u g i j X else 0

def kAt (X : State G) (i j : Fin n) :=
  if Close G R i j then polar G u g g X i j else 0

def Ht := fieldSum G u (fun X i j => hAt G u g R i j X)
def Kt := fieldSum G u (kAt G u g R)

theorem hAt_nn (hu : ∀ i, 0 < u i) (i j : Fin n) (X : State G) :
    0 ≤ hAt G u g R i j X := by
  unfold hAt
  split
  · exact diff_nonneg G u g hu _ _ _
  rfl

theorem Ht_nn (hu : ∀ i, 0 < u i) : 0 ≤ Ht G u g R := by
  unfold Ht fieldSum
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun X _ => ?_
  exact mul_nonneg (hardCore_pos G u hu X).le (hAt_nn G u g R hu i j X)

theorem Kt_eq (hr : 1 ≤ R) :
    Kt G u g R = K G u g - H G u g + Ht G u g R := by
  simp only [Kt,K,H,Ht,mean,fieldSum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  by_cases hc : Close G R i j
  · simp [kAt,hAt,hc]
  have he : i ≠ j := by rintro rfl; exact hc close_refl
  have ha : ¬ G.Adj i j := fun h => hc ((close_adj h).mono hr)
  simp [kAt,hAt,hc,polar,diffTerm,he,ha,sq]

theorem Ht_ball :
    Ht G u g R = ∑ i, ∑ j ∈ ball G R i, mean (hardCore G u) (diffTerm G u g i j) := by
  unfold Ht fieldSum
  refine sum_congr rfl fun i _ => ?_
  rw [ball,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [mean_idx]
  by_cases h : Close G R i j <;> simp [hAt,h,mean]

theorem lower {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hr : 1 ≤ R) :
    E G u g + Ht G u g R ≤ Kt G u g R + 1.05*d*E G u g := by
  rw [Kt_eq G u g R hr]
  linarith only [lower_bound G u g hd hu hu']

theorem site_birth (hu : ∀ i, 0 < u i) (f : State G → ℝ) (j : Fin n) :
    siteCost G u f j =
      mean (hardCore G u) (fun X => u j * (birthGradient G f j X)^2) := by
  rw [siteCost,mean_idx,mean_idx]
  apply mul_left_cancel₀ (partition_pos G u (fun i => (hu i).le)).ne'
  rw [← raw_eq G u hu,← raw_eq G u hu,raw_death]
  unfold raw
  refine sum_congr rfl fun X _ => ?_
  by_cases h : Available G X j <;> simp [birthGradient,h]

theorem conditional {d : ℕ} {a C : ℝ} (B : Finset (Fin n)) (f : State G → ℝ)
    (ha : 0 < a) (hl : UniformLSI d a C)
    (hd : DegreeLE G d) (hs : SingleCycle (G.comap (fun i : ↥B => i.val)))
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) :
    blockLoss G (hardCore G u) f B ≤ C * ∑ i ∈ B, siteCost G u f i := by
  have hp (i) := ha.trans_le (hu i).1
  have hμ (Y) := hardCore_pos G u hp Y
  have he : (∑ i ∈ B, siteCost G u f i) = mean (hardCore G u) (death G B f) := by
    simp only [death,siteCost,mean,mul_sum]
    rw [sum_comm]
  rw [he,fiber_loss G _ B hμ,← mean_step (fiber_kernel G _ B hμ) (fiber_reversible G _ B) (death G B f)]
  rw [mean,mean,mul_sum]
  refine sum_le_sum fun Y _ => ?_
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (hμ Y).le
  change phiEnt _ _ ≤ C * mean (fiberK G (hardCore G u) B Y) (death G B f)
  rw [restore_entropy G B Y u f hp,restore_energy G B Y u f hp]
  exact hl _ _ (degree_comap G _ Subtype.val_injective hd) (residual_cycle G B Y hs)
    (fun i => u i.val) (fun i => hu i.val) (f ∘ restore G B Y)
end
end Transition.Trunc
#print axioms Transition.Trunc.Kt_eq
#print axioms Transition.Trunc.conditional
