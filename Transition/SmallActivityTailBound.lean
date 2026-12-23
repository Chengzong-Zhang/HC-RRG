import Transition.SmallActivityPinEstimate
import Transition.SmallActivityCut
import Transition.SmallActivityFieldH
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)
    (B : Fin n → Finset (Fin n))

def labelMean (i : Fin n) :=
  condSq G (hardCore G u) (weightedField G u g i) (B i)

def tailMass (α : ℝ) :=
  ∑ i, mean (hardCore G u) (fun X =>
    if labelMean G u g B i X < α * (u i * (g i X)^2) then u i * (g i X)^2 else 0)

theorem tail_bound {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ∀ G : Graph n, DegreeLE G d →
      ∀ u : Fin n → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
      ∀ g : Field G, Legal G g → ∀ B : Fin n → Finset (Fin n),
      (∀ i, SingleCycle (G.comap (fun j : ↥(B i) => j.val))) →
      ∀ α : ℝ, 0 < α → α < exp (-1) →
      tailMass G u g B α ≤ L/(log (1/α)-1) * (E G u g + H G u g) := by
  obtain ⟨C,hC,hl⟩ := uniform_lsi hd ha ha'
  let D := 1.05*((d:ℝ)+1)
  have hD : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨C*D,mul_pos hC (zero_lt_one.trans_le hD),?_⟩
  intro m J hJ v hv k hk A hA α hα hα'
  have hp (i) := ha.trans_le (hv i).1
  have hμ (X) := hardCore_pos J v hp X
  have hcut : 0 < log (1/α)-1 := by
    have he := Real.log_lt_log hα hα'
    rw [Real.log_exp] at he
    rw [one_div,Real.log_inv]
    linarith
  have hs (i) :
      (log (1/α)-1) * mean (hardCore J v) (fun X =>
        if labelMean J v k A i X < α * (v i * (k i X)^2) then v i * (k i X)^2 else 0) ≤
        C * birthEnergy J v (weightedField J v k i) := by
    have he (X) : (weightedField J v k i X)^2 = v i * (k i X)^2 := by
      simp [weightedField,mul_pow,Real.sq_sqrt (hp i).le]
    refine le_trans ?_ (conditional_lsi J _ v (weightedField J v k i) ha hC.le hl hJ (hA i) hv)
    simpa only [he,labelMean] using tail_entropy J _ (weightedField J v k i) hμ (A i) hα
  have hsum := sum_le_sum (s:=univ) (fun i _ => hs i)
  rw [← mul_sum,← mul_sum] at hsum
  have hh := H_nonneg J v k hp
  have hm : (∑ i, birthEnergy J v (weightedField J v k i)) ≤ D * (E J v k + H J v k) := by
    refine (field_charge J v k hJ hp (fun i => (hv i).2) hk).trans ?_
    change H J v k + D * E J v k ≤ _
    linarith only [mul_le_mul_of_nonneg_right hD hh]
  rw [div_mul_eq_mul_div,le_div_iff₀ hcut,mul_comm _ (log _ - 1),mul_assoc C]
  exact hsum.trans (mul_le_mul_of_nonneg_left hm hC.le)
end
end Transition.Local
#print axioms Transition.Local.tail_bound
