import Transition.SmallActivityRegular
import Transition.SmallActivityLemma161
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)

theorem fiber_osc {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ c)
    (B : Finset (Fin n)) (X Y : State G) (hy : Y ∈ extFiber G B X) :
    |t Y - t X| ≤ 2*B.card*c := by
  have hx : X ∈ extFiber G B X := by simp [extFiber]
  have hm (Z) (hz : Z ∈ extFiber G B X) : ∃ W, restore G B X W = Z := by
    obtain ⟨W,e⟩ := unpin_all G B X _ (free_subset G B X hz)
    exact ⟨W,by rw [restore,e,join_free G B X hz]⟩
  obtain ⟨Z,hz⟩ := hm X hx
  obtain ⟨W,hw⟩ := hm Y hy
  have hh : ∀ U i (hi : Available (Residual G B X) U i),
      |t (restore G B X (insertState _ U i hi)) - t (restore G B X U)| ≤ c := by
    intro U i hi
    rw [restore_insert]
    exact he _ _ _
  have hb := oscillation (Residual G B X) (t ∘ restore G B X) hc hh W Z
  simp only [Function.comp_apply,hz,hw,Fintype.card_coe] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by norm_num)) hc)

theorem root_potential (hu : ∀ i, 0 < u i) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ c)
    (B : Finset (Fin n)) (h : State G → ℝ) :
    V G u t h ≤ V G u t (root G u B h) + 2*B.card*c*mean (hardCore G u) (fun X => h X^2) := by
  let ν := hardCore G u
  let P := piR G u B
  let H := fun X => h X^2
  have hp : IsKernel P := fiber_kernel G ν B (hardCore_pos G u hu)
  have hr : IsReversible ν P := fiber_reversible G ν B
  have hn (X) : 0 ≤ step P H X := sum_nonneg fun Y _ => mul_nonneg (hp.1 X Y) (sq_nonneg _)
  have hroot (X) : root G u B h X ^ 2 = step P H X := sq_sqrt (hn X)
  unfold V
  simp only [hroot]
  rw [← mean_step hp hr (fun X => t X * h X^2),← mean_step hp hr (fun X => h X^2)]
  unfold mean
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm (2*B.card*c),← mul_add,← add_mul]
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  rw [step,step,mul_sum]
  refine sum_le_sum fun Y _ => ?_
  rw [mul_left_comm (t X + _)]
  by_cases hy : Y ∈ extFiber G B X
  · have hh := (abs_le.mp (fiber_osc G t hc he B X Y hy)).2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hh] :
      t Y ≤ t X + 2*B.card*c) (sq_nonneg _)) (hp.1 X Y)
  simp [P,piR,fiberK,hy]

theorem picone_layer (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (ht : Equation G u f t)
    {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ c)
    (B : Finset (Fin n)) (v : State G → ℝ) {L : ℕ} {C : ℝ}
    (hs : ∀ h, birthEnergy G u (root G u B h) ≤ D G u Bᶜ h + (1/2)*D G u B h +
      C*D G u (rim G B L) h) :
    let h := fun X => f X * v X
    D G u B h ≤ 2*Dir G u f v + 2*C*D G u (rim G B L) h +
      4*c*(B.card)*mean (hardCore G u) (fun X => h X^2) := by
  intro h
  have hp := root_potential G u t hu hc he B h
  have hb := (picone_lower G u f t hu hf ht _).trans (hs h)
  have hj : birthEnergy G u h - V G u t h = Dir G u f v := picone G u f t hu ht v
  have hd : birthEnergy G u h = D G u B h + D G u Bᶜ h :=
    (sum_siteCost G u h hu).symm.trans (sum_add_sum_compl B (siteCost G u h)).symm
  linarith only [hp,hb,hj,hd]
end
end Transition.RandomMark
#print axioms Transition.RandomMark.picone_layer