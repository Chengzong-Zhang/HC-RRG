import Transition.SmallActivityLog
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000

def budget (d : ℕ) (γ : ℝ) := 1 + 1.05*d + γ
def iw (d : ℕ) (W : ℝ) := π^2*(1+2.1*d)/W^2
def tailFactor (L α : ℝ) := L/(log (1/α)-1)
def lostFactor (d : ℕ) (γ τ : ℝ) := γ+1.05*d*τ⁻¹
def geomFactor (α W : ℝ) := α * (1-exp (-2*W))
def crossFactor (ζ W : ℝ) := 2.1*ζ*exp (4*W)

structure Parameters (d : ℕ) (γ L τ W α ζ : ℝ) : Prop where
  t : 0 < τ
  w : 1 ≤ W
  a : 0 < α
  a' : α < exp (-1)
  z : 0 < ζ
  ims : iw d W * budget d γ ≤ γ/8
  adj : 1.05*d*τ ≤ γ/8
  lost : lostFactor d γ τ * (tailFactor L α * budget d γ) ≤ γ/8
  cross : crossFactor ζ W ≤ γ/8 * geomFactor α W

theorem geom_pos {W α : ℝ} (hw : 0 < W) (ha : 0 < α) : 0 < geomFactor α W :=
  mul_pos ha (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

theorem tail_pos {L α : ℝ} (hl : 0 < L) (ha : 0 < α) (ha' : α < exp (-1)) :
    0 < tailFactor L α := by
  have hh := log_lt_log ha ha'
  rw [log_exp] at hh
  unfold tailFactor
  rw [one_div,log_inv]
  exact div_pos hl (by linarith)

theorem parameters {d : ℕ} (hd : 3 ≤ d) {γ L : ℝ} (hγ : 0 < γ) (hl : 0 < L) :
    ∃ τ W α ζ, Parameters d γ L τ W α ζ := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let τ := γ/8/(1.05*d)
  let B := budget d γ
  let P := π^2*(1+2.1*d)
  have hB : 0 < B := by unfold B budget; positivity
  have ht : 0 < τ := by unfold τ; positivity
  have hP : 0 < P := by unfold P; positivity
  let W := 1 + P*B/(γ/8)
  have hw : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have hw' : 0 < W := zero_lt_one.trans_le hw
  let D := lostFactor d γ τ
  have hD : 0 < D := by unfold D lostFactor; positivity
  let Y := 2 + D*L*B/(γ/8)
  have hy : 1 < Y := by unfold Y; linarith [show 0 < D*L*B/(γ/8) by positivity]
  let α := exp (-Y)
  have ha : 0 < α := exp_pos _
  have ha' : α < exp (-1) := exp_lt_exp.mpr (by linarith)
  let ζ := (γ/8 * geomFactor α W)/(2.1 * exp (4*W))
  have hz : 0 < ζ := div_pos (mul_pos (by positivity) (geom_pos hw' ha)) (by positivity)
  refine ⟨τ,W,α,ζ,ht,hw,ha,ha',hz,?_,?_,?_,?_⟩
  · change P/W^2 * B ≤ γ/8
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (γ/8),
      ← div_le_iff₀ (by positivity)]
    exact le_trans (show P*B/(γ/8) ≤ W by unfold W; linarith) (by nlinarith)
  · unfold τ
    rw [mul_div_cancel₀ _ (by positivity : 1.05*(d:ℝ) ≠ 0)]
  · change D*(L/(log (1/exp (-Y))-1)*B) ≤ γ/8
    rw [one_div,log_inv,log_exp,neg_neg,div_mul_eq_mul_div,← mul_div_assoc,
      div_le_iff₀ (by linarith),mul_comm (γ/8),← div_le_iff₀ (by positivity)]
    rw [← mul_assoc D L B]
    unfold Y
    linarith
  unfold crossFactor ζ
  rw [mul_comm (2.1:ℝ),mul_assoc,div_mul_cancel₀ _ (by positivity)]
end
end Transition.Amp
#print axioms Transition.Amp.parameters
