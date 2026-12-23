import Transition.CandidateDeviation
import Transition.RelaxedUnion
import Transition.RootSpec
namespace Transition.Relaxed
open Real Finset
noncomputable section
open Classical
variable {n d : ℕ}

theorem vacancy (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ L d/(16*d)) :
    exp (-(L d)/4)/2 ≤ P8Hardcore.Pairing.vacancyFraction d x := by
  have he := (le_div_iff₀ (by positivity : 0 < 16*(d:ℝ))).mp hu
  have hl : L d ≤ d := by unfold L; linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<d)]
  have h : x ≤ 1/16 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<d)
    linarith
  have hp : 0 < 1-x := by linarith
  have h1 : exp (-(4*x)) ≤ (1 - 2*x)/(1-x) := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by
      exact div_nonneg (by linarith) hp.le))
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  have h2 : exp (-(L d)/4) ≤ ((1 - 2*x)/(1-x))^d := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h1 d)
    rw [← exp_nat_mul,exp_le_exp]
    linarith
  unfold P8Hardcore.Pairing.vacancyFraction
  rw [div_eq_inv_mul]
  exact mul_le_mul (by linarith) h2 (exp_nonneg _) hp.le

def few (B : Finset (Fin n)) (p : Transition.Pairing n d) :=
  noInternalPairs B p ∧
    ((untouched B (observe ∅ B true p)).card:ℝ) < n * exp (-(L d)/4) / 4

theorem low_support (hn : 0 < n) (hd : 0 < d) {i : ℕ}
    (hi : (i:ℝ) ≤ N n d * L d / 16) :
    (i:ℝ)/n ≤ L d/(16*d) ∧ 2*i ≤ n := by
  have h : (i:ℝ)/n ≤ L d/(16*d) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
    exact hi.trans_eq (by unfold N; ring)
  have hl : L d ≤ d := by unfold L; linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<d)]
  have hh : (i:ℝ)/n ≤ 1/2 := h.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [div_le_iff₀ (by positivity)] at hh
  exact ⟨h, by exact_mod_cast (by linarith : 2*(i:ℝ) ≤ n)⟩

theorem pairing_mono {E F : Transition.Pairing n d → Prop} (h : ∀ p, E p → F p) :
    uniformFunctionPairingProb n d E ≤ uniformFunctionPairingProb n d F := by
  unfold uniformFunctionPairingProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _,h p (mem_filter.mp hp).2⟩

theorem few_prob (hn : 0 < n) (hd : 0 < d) (B : Finset (Fin n))
    (hi : (B.card:ℝ) ≤ N n d * L d / 16) :
    uniformFunctionPairingProb n d (few B) ≤
      2*((n:ℝ)*d+1)*exp (-(n * exp (-(L d)/4)/48)) := by
  obtain ⟨hu,hhalf⟩ := low_support hn hd hi
  let v := (n:ℝ)*P8Hardcore.Pairing.vacancyFraction d ((B.card:ℝ)/n)
  have hv : n * exp (-(L d)/4)/2 ≤ v := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (vacancy hd (by positivity) hu) (Nat.cast_nonneg _)
  have hp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hf := first_exposure_failure ∅ B hn hd hhalf (by positivity : 0 < v/2)
  refine le_trans ?_ (hf.trans ?_)
  · refine pairing_mono ?_
    intro p h
    obtain ⟨hS,hbad⟩ := h
    refine ⟨hS,?_⟩
    change v/2 < v - ((untouched B (observe ∅ B true p)).card:ℝ)
    linarith
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
    change n * exp (-(L d)/4)/48 ≤ (v/2)^2/(4*(v+v/2))
    rw [show (v/2)^2/(4*(v+v/2)) = v/24 by field_simp; ring]
    linarith
end
end Transition.Relaxed
