import Transition.EscapeCorrection
import Transition.SmallActivityTiltedDB

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical P8Hardcore Spread
variable {n d : ℕ} (G : Graph n) (w : ℝ) (f : State G → ℝ) (F : Fin n → State G → ℝ)

theorem sum_edges :
    ∑ i, dbErr G (fun _ => w) f i (F i) =
      mean (law G w) (fun X => f X^2 * ∑ i, signedEdge G w F i X) := by
  unfold dbErr upper mean law
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold signedEdge
  split_ifs <;> ring

theorem edge_young (hw : 0 < w) (hu : w ≤ 1.05) (hF : ∀ i X, |F i X| ≤ 1) (t : ℝ) :
    2*t*mean (law G w) (fun X => f X^2 * ∑ i, signedEdge G w F i X) ≤
      birthEnergy G (fun _ => w) f + t^2*(4.1*n)*normSq (law G w) f := by
  rw [← sum_edges,← Local.sum_siteCost G (fun _ => w) f (fun _ => hw),mul_sum]
  have hh (i) : 2*t*dbErr G (fun _ => w) f i (F i) ≤
      Local.siteCost G (fun _ => w) f i + t^2*(4.1*normSq (law G w) f) := by
    refine (db_estimate G _ f (fun _ => hw) (fun _ => hu) i _ (hF i) t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)))
    unfold normSq law
    linarith only [b_upper G (fun _ => w) f (fun _ => hw) i]
  refine (sum_le_sum (fun i _ => hh i)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

set_option maxHeartbeats 1200000 in
theorem energy_unit [NeZero n] (hw : 0 < w) (hu : w ≤ 1.05)
    (hF : ∀ i X, |F i X| ≤ 1) {κ : ℝ} (hk : 0 < κ)
    (hf : ∀ X, f X ≠ 0 → (∑ i, signedEdge G w F i X) ≤ -κ*n) :
    κ^2/20 * normSq (law G w) f ≤ dirichlet (law G w) (heatBath G w) f := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : ∀ X, 0 ≤ law G w X := fun X => (hardCore_pos G _ (fun _ => hw) X).le
  have hN : 0 ≤ normSq (law G w) f := by
    unfold normSq mean
    exact sum_nonneg fun X _ => mul_nonneg (hp X) (sq_nonneg (f X))
  have he : mean (law G w) (fun X => f X^2 * ∑ i, signedEdge G w F i X) ≤
      normSq (law G w) f * (-κ*n) := by
    unfold normSq mean
    rw [sum_mul]
    apply sum_le_sum
    intro X _
    by_cases hx : f X = 0
    · simp [hx]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf X hx) (sq_nonneg _)) (hp X)
  have h := (mul_le_mul_of_nonpos_left he (by linarith : 2*(-κ/5) ≤ 0)).trans
    (edge_young G w f F hw hu hF (-κ/5))
  have ha := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ κ^2*n*normSq (law G w) f by positivity)
  have hdiri : dirichlet (law G w) (heatBath G w) f =
      birthEnergy G (fun _ => w) f / ((Fintype.card (Fin n):ℝ)*(1+w)) := by
    refine Eq.trans (congrArg (fun S => @dirichlet _ S (law G w) (heatBath G w) f)
      (Small.stateFintype_eq G)) ?_
    exact dirichlet_heatBath G w hw f
  rw [hdiri,Fintype.card_fin,le_div_iff₀ (by positivity)]
  linarith only [ha,h,mul_nonneg (show 0 ≤ κ^2*n by positivity) hN]

theorem energy_edge [NeZero n] (hw : 0 < w) (hu : w ≤ 1.05)
    {M κ : ℝ} (hM : 0 < M) (hF : ∀ i X, |F i X| ≤ M) (hk : 0 < κ)
    (hf : ∀ X, f X ≠ 0 → (∑ i, signedEdge G w F i X) ≤ -κ*n) :
    (κ/M)^2/20 * normSq (law G w) f ≤ dirichlet (law G w) (heatBath G w) f := by
  refine energy_unit G w f (fun i X => F i X/M) hw hu (fun i X => ?_) (div_pos hk hM) ?_
  · rw [abs_div,abs_of_pos hM]
    exact (div_le_one hM).mpr (hF i X)
  intro X hx
  have he (i : Fin n) : signedEdge G w (fun j Y => F j Y/M) i X = signedEdge G w F i X/M := by
    unfold signedEdge
    split_ifs <;> ring
  simp_rw [he]
  rw [← sum_div]
  exact (div_le_div_of_nonneg_right (hf X hx) hM.le).trans_eq (by ring)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.energy_edge
