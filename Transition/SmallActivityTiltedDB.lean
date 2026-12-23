import Transition.SmallActivityBalance
namespace Transition.Spread
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : State G → ℝ)

theorem b_upper (hu : ∀ i, 0 < u i) (i : Fin n) :
    birth G u i (fun X => (R X)^2) ≤ mean (hardCore G u) (fun X => (R X)^2) := by
  rw [← db G u hu,upper]
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  dsimp only
  split
  · exact le_rfl
  exact sq_nonneg _

theorem tilted_sum (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (F : Fin n → State G → ℝ) (hf : ∀ i X, |F i X| ≤ 1) (t : ℝ)
    (hnorm : mean (hardCore G u) (fun X => (R X)^2) = 1) :
    2*t*(∑ i, dbErr G u R i (F i)) ≤ birthEnergy G u R + t^2*(4.1*n) := by
  rw [← sum_siteCost G u R hu,mul_sum]
  have hh (i) : 2*t*dbErr G u R i (F i) ≤ siteCost G u R i + t^2*4.1 := by
    refine (db_estimate G u R hu hu' i _ (hf i) t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)))
    linarith only [hnorm,b_upper G u R hu i]
  refine (sum_le_sum (fun i _ => hh i)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

/-- A bounded test may depend on the root. The bound applies before lifting
and gives convergence of every averaged detailed-balance discrepancy. -/
theorem tilted_db (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (F : Fin n → State G → ℝ) (hf : ∀ i X, |F i X| ≤ 1)
    (hnorm : mean (hardCore G u) (fun X => (R X)^2) = 1) :
    ((∑ i, dbErr G u R i (F i))/n)^2 ≤ 4.1 * (birthEnergy G u R / n) := by
  by_cases hn : n = 0
  · simp [hn]
  let b := ∑ i, dbErr G u R i (F i)
  have h := tilted_sum G u R hu hu' F hf (b/(4.1*n)) hnorm
  change 2*(b/(4.1*n))*b ≤ _ at h
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  change (b/n)^2 ≤ _
  let c := b/(4.1*n)
  have hc : c * (4.1*n) = b := div_mul_cancel₀ _ (by positivity)
  change 2*c*b ≤ birthEnergy G u R + c^2*(4.1*n) at h
  have h1 : c^2 * (4.1*n) ≤ birthEnergy G u R := by
    linarith only [h,congrArg (c * ·) hc]
  have h2 : b^2 ≤ (4.1*n)*birthEnergy G u R := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 4.1*n))
    rw [← hc]; ring
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hn']
  exact (mul_le_mul_of_nonneg_right h2 hn'.le).trans_eq (by ring)
end
end Transition.Spread
#print axioms Transition.Spread.tilted_db
