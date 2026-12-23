import Transition.SmallActivityMarkTransfer
namespace Transition.Spread
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : State G → ℝ)

def tilted (X : State G) := (R X)^2 * hardCore G u X
def rootedAdj (X : State G) (i j : Fin n) :=
  if G.Adj i j then u i * u j * (z G g R i X * z G g R j X) else 0

def rootedDiff (k : ℕ) (X : State G) (i j : Fin n) :=
  if Close G k i j ∧ i ≠ j ∧ ¬ G.Adj i j then
    if hj : Available G X j then
      u i * u j * (z G g R i (insertState G X j hj)-z G g R i X)^2
    else 0
  else 0

theorem root_energy (hu : ∀ i, 0 < u i) {M : ℝ} (hf : Diffuse G u g R M) (hn : 0 < n) :
    mean (tilted G u R) (fun X => (∑ i, u i * z G g R i X ^ 2)/n) = E G u g := by
  rw [state_E,mean,mean]
  refine sum_congr rfl fun X _ => ?_
  dsimp only [tilted,Q]
  rw [sum_div,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mass,z,mul_pow,sq_sqrt (Nat.cast_nonneg _),← restore G u g R hu hf X i]
  field_simp <;> ring

theorem root_adj (hu : ∀ i, 0 < u i) {M : ℝ} (hf : Diffuse G u g R M) (hn : 0 < n) :
    mean (tilted G u R) (fun X => (∑ i, ∑ j, rootedAdj G u g R X i j)/n) =
    fieldSum G u (fun X i j => if G.Adj i j then adjProd G u g X i j else 0) := by
  rw [state_sum,mean,mean]
  refine sum_congr rfl fun X _ => ?_
  simp only [tilted,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ha : G.Adj i j
  · rw [rootedAdj,if_pos ha,if_pos ha,mul_comm ((R X)^2),mul_assoc,← mul_div_assoc,
      weighted_adj G u g R hu hf,mul_div_cancel_left₀ _ (by positivity)]
  simp [rootedAdj,ha]

theorem root_H (k : ℕ) (hn : 0 < n) :
    mean (tilted G u R) (fun X => (∑ i, ∑ j, rootedDiff G u g R k X i j)/n) =
    fieldSum G u (edgeMark G u g R k) := by
  rw [state_sum,mean,mean]
  refine sum_congr rfl fun X _ => ?_
  simp only [tilted,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : Close G k i j ∧ i ≠ j ∧ ¬ G.Adj i j
  · rw [rootedDiff,edgeMark,if_pos h,if_pos h]
    by_cases hj : Available G X j
    · simp only [dif_pos hj,z,← mul_sub,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
      field_simp <;> ring
    simp [hj]
  simp [rootedDiff,edgeMark,h]

theorem Ht_mono (hu : ∀ i, 0 < u i) {k T : ℕ} (hk : k ≤ T) :
    Trunc.Ht G u g k ≤ Trunc.Ht G u g T := by
  unfold Trunc.Ht fieldSum
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  dsimp only
  by_cases h : Close G k i j
  · rw [Trunc.hAt,if_pos h,Trunc.hAt,if_pos (h.mono hk)]
  rw [Trunc.hAt,if_neg h]
  exact Trunc.hAt_nn G u g T hu i j X

theorem root_transfer {M ε : ℝ} (hu : ∀ i, 0 < u i) (hM : 0 ≤ M) (he : 0 < ε)
    (hf : Diffuse G u g R M) {d : ℕ} (hd : DegreeLE G d) {k T : ℕ} (hk : k ≤ T) (hn : 0 < n) :
    mean (tilted G u R) (fun X => (∑ i, ∑ j, rootedDiff G u g R k X i j)/n) ≤
      (1+ε) * Trunc.Ht G u g T +
      ((1+1/ε)*((d:ℝ)+1)^k*M) * (birthEnergy G u R / n) := by
  rw [root_H G u g R k hn]
  exact (transfer G u g R hu hM he hf hd k).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Ht_mono G u g hu hk) (by positivity))
      (le_of_eq (by ring)))
end
end Transition.Spread
#print axioms Transition.Spread.root_energy
#print axioms Transition.Spread.root_adj
#print axioms Transition.Spread.root_transfer
