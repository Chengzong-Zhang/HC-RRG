import Transition.SmallActivitySmoothObs
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B R J : Finset (Fin n)} {i : Fin n} {X X' : State G}

theorem pi_prob (hu : ∀ i, 0 < u i) (R : Finset (Fin n)) (X : State G) :
    IsProbability (piR G u R X) :=
  let hk := fiber_kernel G (hardCore G u) R (hardCore_pos G u hu)
  ⟨hk.1 X,hk.2 X⟩

theorem pi_const (R : Finset (Fin n)) (h : X' ∈ extFiber G R X) :
    piR G u R X' = piR G u R X := by
  have he : extFiber G R X' = extFiber G R X := by simp [extFiber,(mem_filter.mp h).2]
  funext Y
  simp only [piR,fiberK,he]

theorem pi_mix (hu : ∀ i, 0 < u i) (X : State G) {T : Finset (Fin n)} (ht : T ⊆ R)
    (F : State G → ℝ) (m t : ℝ) (h : ∀ Y ∈ extFiber G R X, |mean (piR G u T Y) F - m| ≤ t) :
    |mean (piR G u R X) F - m| ≤ t := by
  let μ := piR G u R X
  let g := step (piR G u T) F
  have hp := pi_prob G u hu R X
  have hs (v) : (∑ Y, μ Y * v) = v := by rw [← sum_mul,hp.2,one_mul]
  have he : mean μ g = mean μ F :=
    mean_step (fiber_kernel G _ T (hardCore_pos G u hu)) (fiber_restrict G _ R X ht) F
  rw [← he,mean,← hs m,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) (hs t).le)
  intro Y _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp.1 Y)]
  by_cases hy : Y ∈ extFiber G R X
  · exact mul_le_mul_of_nonneg_left (h Y hy) (hp.1 Y)
  simp [μ,piR,fiberK,hy]

def costVac (d : ℕ) : ℝ := 3^((d+1)^2)

theorem pi_jump (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (hd : DegreeLE G d) (hf : Flip G i X X') (F : State G → ℝ)
    (hF : Uses G (R \ Part.N G R i) F) (t : ℝ)
    (hc : ∀ S, S ⊆ R → S ⊆ ball G 2 i → |covAt G (piR G u R X) (vacant G S) F| ≤ t) :
    |mean (piR G u R X') F - mean (piR G u R X) F| ≤ costVac d * t := by
  have ht : R \ Part.N G R i ⊆ R := sdiff_subset
  refine pi_mix G u hu X' ht F _ _ (fun Y hy => ?_)
  obtain ⟨S,hs,hb,he⟩ := common_vac G R X X' i hf Y hy
  let q := mean (piR G u R X) (vacant G S)
  let D := mean (piR G u (R \ Part.N G R i) Y) F - mean (piR G u R X) F
  have hq : 0 ≤ q := sum_nonneg fun Z _ => mul_nonneg ((pi_prob G u hu R X).1 Z)
    (by unfold vacant;split <;> norm_num)
  have hq' : 1 ≤ costVac d * q := (vac_floor G u hu hu' hs X).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      ((card_le_card hb).trans (Spread.ball_card G hd i 2))) hq)
  have hh := hc S hs hb
  unfold covAt piR at hh
  rw [pi_change G u hu hs ht X Y he hF,← mul_sub,abs_mul] at hh
  change |q| * |D| ≤ t at hh
  rw [abs_of_nonneg hq] at hh
  have hp : 0 ≤ costVac d := by unfold costVac;positivity
  exact le_trans (le_mul_of_one_le_left (abs_nonneg D) hq')
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hh hp)
end
end Transition.Smooth
#print axioms Transition.Smooth.pi_jump