import Transition.SmallActivityTurn
import Transition.SmallActivityAngleSupport
import Transition.SmallActivityTruncate
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

variable (P : Fin n → Fin n → Prop)
def mask (X : State G) (i j : Fin n) :=
  if i = j ∨ G.Adj i j ∨ P i j then polar G u g g X i j else 0

def masked := fieldSum G u (mask G u g P)

theorem masked_full : masked G u g (fun _ _ => True) = K G u g := by
  simp [masked,mask,K,fieldSum]

theorem masked_truncated (R : ℕ) :
    masked G u g (Part.Close G R) = K G u g - H G u g + Trunc.Ht G u g R := by
  simp only [masked,K,H,Trunc.Ht,mean,fieldSum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  by_cases hc : Part.Close G R i j
  · simp [mask,Trunc.hAt,hc]
  by_cases he : i = j
  · simp [mask,Trunc.hAt,diffTerm,he]
  by_cases ha : G.Adj i j <;> simp [mask,Trunc.hAt,hc,polar,diffTerm,he,ha,sq]

variable (W C : ℝ)
theorem mask_bound (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) (X : State G) (i j : Fin n) :
    mask G u (light G u g W C) P X i j + mask G u (heavy G u g W C) P X i j ≤
      mask G u g P X i j + penalty W * turn G u g X i j +
      1.05*penalty W * (if G.Adj i j then mass G u g X i + mass G u g X j else 0) := by
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  have ht := mul_nonneg hp (turn_nonneg G u g hu X i j)
  by_cases he : i = j
  · subst j
    simp only [mask,polar,eq_self_iff_true,true_or,if_true,SimpleGraph.irrefl,if_false,mul_zero,
      add_zero,← sq,← mul_add,squares]
    exact le_add_of_nonneg_right ht
  by_cases ha : G.Adj i j
  · simp only [mask,ha,true_or,or_true,if_true,polar,if_neg he]
    refine (adj G u g W C hu hu' X i j).trans ?_
    exact add_le_add (le_add_of_nonneg_right ht) le_rfl
  by_cases h : P i j
  · simp only [mask,h,or_true,if_true,polar,if_neg he,if_neg ha,mul_zero,add_zero,← sq]
    exact gradient G u g W C hu X i j
  simpa [mask,he,ha,h] using ht

theorem bound {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    masked G u (light G u g W C) P + masked G u (heavy G u g W C) P ≤
      masked G u g P + penalty W * I G u g + 1.05 * penalty W * (2 * (d:ℝ) * E G u g) := by
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (adj_cost G u g hd hu) (by positivity)))
  simp only [masked,I,fieldSum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
  rw [mul_left_comm (penalty W),mul_left_comm (1.05 * penalty W),
    ← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (mask_bound G u g P W C hu hu' X i j) (hardCore_pos G u hu X).le

theorem br_ims {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    E G u (light G u g W C) + E G u (heavy G u g W C) = E G u g ∧
    masked G u (light G u g W C) P + masked G u (heavy G u g W C) P ≤
      masked G u g P + (π^2*(1+2.1*d)/W^2) * (I G u g + E G u g) := by
  refine ⟨energy G u g W C,(bound G u g P W C hd hu hu').trans ?_⟩
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  rw [show π^2*(1+2.1*d)/W^2 = penalty W * (1+2.1*d) by unfold penalty; ring]
  linarith only [mul_nonneg hp (E_nonnegative G u g hu),
    mul_nonneg (mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) d)) (I_nonneg G u g hu)]
end
end Transition.Angle
#print axioms Transition.Angle.br_ims

namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

def cutoff (T : Option ℕ) (i j : Fin n) : Prop :=
  match T with
  | none => True
  | some r => Part.Close G r i j

def trunc (T : Option ℕ) :=
  match T with
  | none => K G u g
  | some r => K G u g - H G u g + Trunc.Ht G u g r

theorem trunc_eq (T : Option ℕ) :
    trunc G u g T = masked G u g (cutoff G T) := by
  cases T with
  | none => exact (masked_full G u g).symm
  | some r => exact (masked_truncated G u g r).symm

theorem split_forms {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hg : Legal G g) {δ B W : ℝ}
    (hδ : 0 < δ) (hb : 1/√δ ≤ B) (hw : 1 ≤ W) :
    ∃ h l : Field G, Legal G h ∧ Legal G l ∧ Supported G l (δ*n) ∧
      (∀ X i, mass G u h X i ≤ B^2*exp (2*W)*Q G u g X/n) ∧
      E G u h + E G u l = E G u g ∧
      ∀ T : Option ℕ, trunc G u h T + trunc G u l T ≤ trunc G u g T +
        (π^2*(1+2.1*d)/W^2)*(I G u g + E G u g) := by
  have hp := zero_lt_one.trans_le hw
  have hb' : 0 < B := lt_of_lt_of_le (by positivity) hb
  let C := √n/B
  obtain ⟨hh,hl⟩ := legal G u g W C hg
  refine ⟨light G u g W C,heavy G u g W C,hh,hl,
    high_support G u g W hu hp hδ hb,low_cap G u g W hu hp hb',energy G u g W C,?_⟩
  intro T
  rw [trunc_eq,trunc_eq,trunc_eq]
  exact (br_ims G u g _ W C hd hu hu').2
end
end Transition.Angle
#print axioms Transition.Angle.split_forms
