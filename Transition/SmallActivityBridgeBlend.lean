import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Transition.Table
noncomputable section
open Classical Finset Filter
open scoped Topology InnerProductSpace
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def blend (a : E) (b : Fin d → E) :=
  ((d:ℝ)+1)⁻¹ • (a + ∑ j, b j)

theorem blend_le {x a : E} {b : Fin d → E} (ha : ‖a‖ ≤ ‖x‖) (hb : ∀ j, ‖b j‖ ≤ ‖x‖) :
    ‖blend a b‖ ≤ ‖x‖ := by
  have h : 0 < (d:ℝ)+1 := by positivity
  rw [blend,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_le_iff₀ h]
  have hsum := (norm_sum_le univ b).trans (sum_le_sum fun j _ => hb j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  exact (norm_add_le _ _).trans (by linarith only [ha,hsum])

theorem blend_fixed {x a : E} {b : Fin d → E} (ha : ‖a‖ ≤ ‖x‖) (hb : ∀ j, ‖b j‖ ≤ ‖x‖) :
    blend a b = x ↔ a = x ∧ ∀ j, b j = x := by
  have h : 0 < (d:ℝ)+1 := by positivity
  constructor
  · intro he
    have h₁ : ⟪a,x⟫_ℝ + ∑ j, ⟪b j,x⟫_ℝ = ((d:ℝ)+1)*‖x‖^2 := by
      have hh := congrArg (fun y => ⟪y,x⟫_ℝ) he
      dsimp only at hh
      rw [blend,real_inner_smul_left,inner_add_left,sum_inner,real_inner_self_eq_norm_sq] at hh
      rw [← hh,mul_inv_cancel_left₀ h.ne']
    have h₂ {y : E} (hy : ‖y‖ ≤ ‖x‖) : ⟪y,x⟫_ℝ ≤ ‖x‖^2 :=
      (real_inner_le_norm y x).trans (by rw [sq];exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    have h₃ (j) : 0 ≤ ‖x‖^2 - ⟪b j,x⟫_ℝ := sub_nonneg.mpr (h₂ (hb j))
    have h₄ : (‖x‖^2 - ⟪a,x⟫_ℝ) + ∑ j, (‖x‖^2 - ⟪b j,x⟫_ℝ) = 0 := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [h₁]
    have h₅ := sum_nonneg (s:=univ) (fun j _ => h₃ j)
    refine ⟨eq_of_norm_le_re_inner_eq_norm_sq (𝕜:=ℝ) ha ?_,fun j =>
      eq_of_norm_le_re_inner_eq_norm_sq (𝕜:=ℝ) (hb j) ?_⟩
    · change ⟪a,x⟫_ℝ = ‖x‖^2
      linarith only [h₄,h₅,h₂ ha]
    change ⟪b j,x⟫_ℝ = ‖x‖^2
    have h₆ := single_le_sum (f:=fun j => ‖x‖^2 - ⟪b j,x⟫_ℝ)
      (fun j _ => h₃ j) (mem_univ j)
    dsimp only at h₆
    linarith only [h₄,h₂ ha,h₃ j,h₆]
  rintro ⟨rfl,hb'⟩
  unfold blend
  simp only [hb',sum_const,card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,add_comm a,← show ((d:ℝ)+1) • a = (d:ℝ) • a + a by rw [add_smul,one_smul],inv_smul_smul₀ h.ne']
end
end Transition.Table
#print axioms Transition.Table.blend_fixed