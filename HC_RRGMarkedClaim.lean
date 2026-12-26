import Transition.SmallActivityMarkCompare
import Transition.SmallActivityMarkAverage
import Transition.SmallActivityLemma161

namespace HC_RRG
open Classical Finset Real P8Hardcore Transition Transition.Local Transition.Smooth
open Transition.Relative
noncomputable section
set_option maxHeartbeats 800000

/-- The seed distribution is fixed independently of the configuration and marks.
Only the resulting table of regions indexed by the mark set enters the estimate. -/
def MarkedClaim : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ R₀ : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ) (G : Graph n) (u : Fin n → ℝ), DegreeLE G d →
        (∀ i, a ≤ u i ∧ u i ≤ 1.05) → ∀ (f t : State G → ℝ),
        (∀ X, 0 < f X) → Equation G u f t → RatioUpper G f C →
        RandomMark.J G u f ≤ C * RandomMark.A G u f →
        ∀ α : ℝ, 0 ≤ α →
        (∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ 2*C*α) →
        ∀ θ : ℝ, RandomMark.Admissible G u f θ →
        ∀ Bstar : ℝ, 0 ≤ Bstar → ∀ (Seed : Type) [Fintype Seed]
          (w : Seed → ℝ), IsProbability w →
        ∀ B : Seed → Finset (Fin n) → Finset (Fin n),
          (∀ e M, pseudo G (B e M) ∧ ((B e M).card:ℝ) ≤ Bstar * M.card) →
          (∑ e, w e * RandomMark.U G u f θ (B e)) ≤
            C₀ * (∑ e, w e * RandomMark.U G u f θ (fun M => rim G (B e M) R₀)) +
              C₀ * (1+Bstar*α) * θ * RandomMark.A G u f

theorem markedClaim : MarkedClaim := by
  intro d hd a ha ha'
  obtain ⟨R₀,P,hP,hSmooth⟩ := lemma161_proved d hd a ha ha' (1/2) (by norm_num)
  refine ⟨R₀,?_⟩
  intro C hC
  let C₀ := 1 + 8*P + RandomMark.baseError P C + 16*C
  have hCpos : 0 < C := by linarith
  have hbase : 0 ≤ RandomMark.baseError P C := by unfold RandomMark.baseError; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; linarith
  have hP₀ : 8*P ≤ C₀ := by dsimp only [C₀]; linarith
  have hbase₀ : RandomMark.baseError P C ≤ C₀ := by dsimp only [C₀]; linarith
  have hC₁ : 16*C ≤ C₀ := by dsimp only [C₀]; linarith
  refine ⟨C₀,hC₀,?_⟩
  intro n G u hdeg hu f t hf ht hr hJ α hα hchange θ hθ Bstar hBstar Seed inst w hw B hB
  have hp (i) := ha.trans_le (hu i).1
  have hs : RandomMark.Smoothing G u R₀ P := by
    intro S hS g
    rw [root_eq]
    exact hSmooth n G u hdeg hu S hS g
  have hA : 0 ≤ RandomMark.A G u f := birthEnergy_nonneg G u hp f
  let error := C₀ * (1+Bstar*α) * θ * RandomMark.A G u f
  let layerCost (e : Seed) := RandomMark.U G u f θ (fun M => rim G (B e M) R₀)
  have hpoint (e : Seed) : RandomMark.U G u f θ (B e) ≤ C₀ * layerCost e + error := by
    have hreg := RandomMark.layer_bound G u f t hp hf ht hθ hs hP.le hCpos.le hα hr hJ hchange
      (B e) (hB e)
    have hR : 0 ≤ layerCost e := (RandomMark.U_range G u f hp hf hθ _).1
    have hcoeff : RandomMark.baseError P C + 16*C*Bstar*α ≤ C₀*(1+Bstar*α) := by
      calc
        _ = RandomMark.baseError P C + (16*C)*(Bstar*α) := by ring
        _ ≤ C₀ + C₀*(Bstar*α) := add_le_add hbase₀
          (mul_le_mul_of_nonneg_right hC₁ (mul_nonneg hBstar hα))
        _ = _ := by ring
    exact hreg.trans (add_le_add (mul_le_mul_of_nonneg_right hP₀ hR)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hθ.1) hA))
  calc
    _ ≤ ∑ e, w e * (C₀ * layerCost e + error) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hpoint e) (hw.1 e)
    _ = ∑ e, (C₀ * (w e * layerCost e) + w e * error) :=
      sum_congr rfl fun e _ => by ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,hw.2,one_mul]

end
end HC_RRG

#print axioms HC_RRG.markedClaim
