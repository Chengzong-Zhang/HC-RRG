import Transition.SmallActivityDecomp
import Transition.SmallActivityBands
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)
open Part
variable (A : Finset (Fin n)) (L : Fin n → Fin n) (X : State G)

def crossing (i j : Fin n) :=
  if G.Adj i j ∧ i ∈ A ∧ j ∈ A ∧ L i ≠ L j then |adjProd G u g X i j| else 0

def U := ∑ i, if i ∉ A then mass G u g X i else 0

def charge (τ : ℝ) (i : Fin n) := 1.05/2 *
  (τ * mass G u g X i + τ⁻¹ * (if i ∉ A then mass G u g X i else 0))

theorem mass_nonneg (hu : ∀ i, 0 < u i) (i : Fin n) :
    0 ≤ mass G u g X i := mul_nonneg (hu i).le (sq_nonneg _)

theorem charge_nonneg (hu : ∀ i, 0 < u i) {τ : ℝ} (ht : 0 < τ) (i : Fin n) :
    0 ≤ charge G u g A X τ i := by
  have hi := mass_nonneg G u g X hu i
  unfold charge
  split <;> positivity

theorem prod_young (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    {τ : ℝ} (ht : 0 < τ) (i j : Fin n) :
    |adjProd G u g X i j| ≤ 1.05/2 * (τ⁻¹ * mass G u g X i + τ * mass G u g X j) := by
  let x := weightedField G u g i X
  let y := weightedField G u g j X
  rw [adjProd,scaled_prod G u g hu,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √(u i)*√(u j))]
  refine (mul_le_mul_of_nonneg_right (root_weight u hu hu' i j) (abs_nonneg _)).trans ?_
  rw [mass,mass,← scaled_sq G u g hu,← scaled_sq G u g hu,abs_mul]
  have hs : 2*(|x| * |y|) ≤ τ⁻¹*x^2 + τ*y^2 := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,← mul_assoc τ τ⁻¹,mul_inv_cancel₀ ht.ne']
    have hh := sq_nonneg (|x| - τ*|y|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
    linarith
  unfold x y at hs
  linarith

theorem charged (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    {τ : ℝ} (ht : 0 < τ) (i j : Fin n) (hi : i ∉ A) :
    |adjProd G u g X i j| ≤ charge G u g A X τ i + charge G u g A X τ j := by
  refine (prod_young G u g X hu hu' ht i j).trans ?_
  unfold charge
  rw [if_pos hi]
  have h1 := mul_nonneg ht.le (mass_nonneg G u g X hu i)
  have h2 := mul_nonneg (inv_nonneg.mpr ht.le) (mass_nonneg G u g X hu j)
  split <;> linarith

theorem off_cost (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    {τ : ℝ} (ht : 0 < τ) (i j : Fin n) :
    removedCost G u g A L X i j ≤ crossing G u g A L X i j +
      if G.Adj i j then charge G u g A X τ i + charge G u g A X τ j else 0 := by
  have h := add_nonneg (charge_nonneg G u g A X hu ht i) (charge_nonneg G u g A X hu ht j)
  by_cases ha : G.Adj i j
  · rw [if_pos ha]
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · simp [removedCost,crossing,ha,together,hi,hj,h]
      have he : adjProd G u g X i j = adjProd G u g X j i := by unfold adjProd; ring
      simpa [removedCost,crossing,ha,together,hj,he,add_comm] using charged G u g A X hu hu' ht j i hj
    simpa [removedCost,crossing,ha,together,hi] using charged G u g A X hu hu' ht i j hi
  simp [removedCost,crossing,ha]

def crossTotal := ∑ i, ∑ j, crossing G u g A L X i j

theorem outside_bound {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) {τ : ℝ} (ht : 0 < τ) :
    blockK G u g A L X ≤ pointK G u g X + crossTotal G u g A L X +
      1.05*d*(τ * Q G u g X + τ⁻¹ * U G u g A X) := by
  refine (retained G u g A L X hu).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    off_cost G u g A L X hu hu' ht i j))).trans ?_)
  simp only [sum_add_distrib]
  refine add_le_add le_rfl ((adj_mass G hd _ (charge_nonneg G u g A X hu ht)).trans_eq ?_)
  simp only [charge,← mul_sum,sum_add_distrib,Q,U]
  ring
end
end Transition.Amp
#print axioms Transition.Amp.outside_bound
