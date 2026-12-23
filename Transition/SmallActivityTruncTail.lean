import Transition.SmallActivityTruncCharge
namespace Transition.Trunc
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : ℕ)

def Tail (d : ℕ) (a L : ℝ) : Prop :=
  ∀ n : ℕ, ∀ J : Graph n, DegreeLE J d →
    ∀ v : Fin n → ℝ, (∀ i, a ≤ v i ∧ v i ≤ 1.05) →
    ∀ k : Field J, Legal J k → ∀ R : ℕ,
    (∀ i, SingleCycle (J.comap (fun j : ↥(ball J R i) => j.val))) →
    ∀ α : ℝ, 0 < α → α < exp (-1) →
      tailMass J v k (ball J R) α ≤ L/(log (1/α)-1) * (E J v k + Ht J v k R)

theorem tail {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ L : ℝ, 0 < L ∧ Tail d a L := by
  obtain ⟨C,hC,hl⟩ := uniform_lsi hd ha ha'
  let D := 1.05*((d:ℝ)+1)
  have hD : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨C*D,mul_pos hC (zero_lt_one.trans_le hD),?_⟩
  intro m J hJ v hv k hk T hA α hα hα'
  have hp (i) := ha.trans_le (hv i).1
  have hμ (X) := hardCore_pos J v hp X
  have hcut : 0 < log (1/α)-1 := by
    have he := Real.log_lt_log hα hα'
    rw [Real.log_exp] at he
    rw [one_div,Real.log_inv]
    linarith
  have hs (i) :
      (log (1/α)-1) * mean (hardCore J v) (fun X =>
        if labelMean J v k (ball J T) i X < α * (v i * (k i X)^2) then v i * (k i X)^2 else 0) ≤
        C * ∑ j ∈ ball J T i, siteCost J v (weightedField J v k i) j := by
    refine le_trans ?_ (conditional J v _ (weightedField J v k i) ha hl hJ (hA i) hv)
    simpa only [scaled_sq J v k hp,labelMean] using
      tail_entropy J _ (weightedField J v k i) hμ (ball J T i) hα
  have hsum := sum_le_sum (s:=univ) (fun i _ => hs i)
  rw [← mul_sum,← mul_sum] at hsum
  have hh := Ht_nn J v k T hp
  have hm : (∑ i, ∑ j ∈ ball J T i, siteCost J v (weightedField J v k i) j) ≤
      D * (E J v k + Ht J v k T) := by
    refine (charge J v k T hJ hp (fun i => (hv i).2) hk).trans ?_
    change Ht J v k T + D * E J v k ≤ _
    linarith only [mul_le_mul_of_nonneg_right hD hh]
  rw [div_mul_eq_mul_div,le_div_iff₀ hcut,mul_comm _ (log _ - 1),mul_assoc C]
  exact hsum.trans (mul_le_mul_of_nonneg_left hm hC.le)
end
end Transition.Trunc
#print axioms Transition.Trunc.tail
