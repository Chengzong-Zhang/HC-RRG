import Transition.SmallActivityQ2
import Transition.SmallActivityRatio
import Transition.SmallActivityOscillation
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)


def constant (d : ℕ) : ℝ := 8 + 12*d + 20*(d:ℝ)^2

theorem bounded_increment {x y α C : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ α)
    (h : y/x ≤ C) (h' : 1/(y/x) ≤ C) :
    |α*log (y^2) - α*log (x^2)| ≤ 2*C*α := by
  have hp := div_pos hy hx
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (one_div_pos.mpr hp)
  rw [show log (1/(y/x)) = -log (y/x) by rw [one_div,log_inv]] at hl
  rw [log_increment hx hy,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*α)]
  have hh : |log (y/x)| ≤ C := abs_le.mpr ⟨by linarith only [hl,h'],by linarith only [hu,h]⟩
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*α)).trans_eq (by ring)

def Euler (d : ℕ) (z α : ℝ) : Prop :=
  DegreeLE G d ∧ 1/(2*(d:ℝ)) ≤ z ∧ z ≤ 1.05 ∧ 0 ≤ α ∧
  normSq (law G z) f = 1 ∧ 0 < birthEnergy G (fun _ => z) f ∧
  (∀ X, 0 < f X ∧ negativeGenerator G (fun _ => z) f X / f X = t X ∧
    t X = α*log (f X ^ 2))

def Estimates (z α C : ℝ) : Prop :=
  (∀ X i (hi : Available G X i),
    1/C ≤ ratio G f X i hi ∧ ratio G f X i hi ≤ C ∧
    |t (insertState G X i hi) - t X| ≤ 2*C*α) ∧
  (∀ X, |t X| ≤ 4*C*n*α) ∧
  Angle.J G (fun _ => z) (birthGradient G f) f ≤ C * birthEnergy G (fun _ => z) f

def rootEnergy :=
  birthEnergy G u (fun X => f X * rootMass G u f (birthGradient G f) X)

def second :=
  mean (fun X => f X^2 * hardCore G u X)
    (fun X => (Angle.relMass G u (birthGradient G f) f X)^2)

theorem regular {d : ℕ} (hd : 3 ≤ d) {z α : ℝ} (h : Euler G f t d z α)
    (hα : α ≤ 1/(8*(d:ℝ))) :
    let C := constant d
    let w := fun _ : Fin n => z
    let A := birthEnergy G w f
    Estimates G f t z α C ∧
    rootEnergy G w f ≤ (4*C*n*α+C)*A ∧
    second G w f ≤ (8*C*n*α+2*C+2*C^2)*A := by
  let C := constant d
  let w := fun _ : Fin n => z
  let A := birthEnergy G w f
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hc1 : 1+2*(d:ℝ) ≤ C := by unfold C constant; linarith [sq_nonneg (d:ℝ)]
  have hc2 : 1+4.2*(d:ℝ)^2 ≤ C := by unfold C constant; linarith [sq_nonneg (d:ℝ)]
  have hC : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨hG,hz0,hz',ha,hn,hA,hf'⟩ := h
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hz0
  have hal : 2*α ≤ z/2 := by
    have hq : 1/(8*(d:ℝ)) = (1/(2*(d:ℝ)))/4 := by ring
    linarith only [hα,hq,hz0]
  have haa : 2*α ≤ 1/2 := by
    have hh : 1/(8*(d:ℝ)) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith only [hα,hh]
  have hf : ∀ X, 0 < f X := fun X => (hf' X).1
  have ht : Equation G w f t := fun X => (div_eq_iff (hf X).ne').mp (hf' X).2.1
  have he : ∀ X, t X = α * log (f X ^ 2) := fun X => (hf' X).2.2
  have hu : ∀ i, 0 < w i := fun _ => hz
  have hR := upper G f t hG hz ha hal hf ht he
  have hL := lower G f t hG hz hz' ha hal haa hf ht he
  have hR' : RatioUpper G f C := fun X i hi => (hR X i hi).trans hc1
  have hL' (X i) (hi : Available G X i) := (hL X i hi).trans hc2
  have hb (X i) (hi : Available G X i) : |t (insertState G X i hi) - t X| ≤ 2*C*α := by
    rw [he,he]
    exact bounded_increment (hf X) (hf _) ha (hR' X i hi) (hL' X i hi)
  have hm (X) : |t X| ≤ 4*C*n*α := by
    have hn' : @normSq _ (Small.stateFintype G) (law G z) f = 1 := by
      rw [← Small.stateFintype_eq G]
      exact hn
    have hh := amplitude G w f t (by positivity) hb hu hn' ha he X
    rw [Fintype.card_fin] at hh
    exact hh.trans_eq (by ring)
  have hj : Angle.J G w (birthGradient G f) f ≤ C*A := by
    refine (J_upper G w f t hG hu (fun _ => hz') hf ht ha he (by simp : (1:ℝ) ≤ 1+2*d) hR).trans ?_
    apply mul_le_mul_of_nonneg_right _ hA.le
    have hh := mul_le_mul_of_nonneg_right haa (by positivity : (0:ℝ) ≤ 1+2*d)
    unfold C constant
    linarith only [hh,hd',sq_nonneg (d:ℝ)]
  have hroot : rootEnergy G w f ≤ (4*C*n*α+C)*A := by
    have hh := root_upper G w f t (birthGradient G f) hu hf ht (fun X => (abs_le.mp (hm X)).2)
    rw [E_gradient] at hh
    rw [add_mul]
    exact hh.trans (add_le_add le_rfl hj)
  refine ⟨⟨fun X i hi => ⟨?_,hR' X i hi,hb X i hi⟩,hm,hj⟩,hroot,?_⟩
  · have hp : 0 < ratio G f X i hi := div_pos (hf _) (hf _)
    exact (div_le_iff₀ hC0).mpr (by rw [mul_comm]; exact (div_le_iff₀ hp).mp (hL' X i hi))
  have hh := (root_dir G w f t (birthGradient G f) hu hf ht).trans hj
  refine (second_moment G w f hu hf hR').trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2*C))).trans_eq ?_
  change 2*((4*C*n*α+C)*A)+2*C*(C*A) = (8*C*n*α+2*C+2*C^2)*A
  ring
end
end Transition.Relative

#print axioms Transition.Relative.regular