import Transition.CandidateFirst
import Transition.CandidateMean
import Transition.RelaxedFineMesh
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {J η : ℝ}

def firstFailure (η : ℝ) (B : Finset (Fin n)) (p : Transition.Pairing n d) :=
  noInternalPairs B p ∧ ¬firstGood B true η (observe ∅ B true p)

theorem first_tail (hn : 0 < n) (hd : 1000 ≤ d)
    (hη : 0 < η) (he : η ≤ 1) (B : Finset (Fin n))
    (hi : (B.card:ℝ) ≤ 0.09*N n d) :
    uniformFunctionPairingProb n d (firstFailure η B) ≤
      2*((n:ℝ)*d+1)*exp (-((n:ℝ)*η^2/16)) := by
  have h1 : 0 < d := by omega
  have hp : 0 < N n d := by unfold N; positivity
  have hx := div_le_self (show 0 ≤ (n:ℝ) by positivity)
    (show (1:ℝ) ≤ d by exact_mod_cast h1)
  change N n d ≤ n at hx
  have hB : 2*B.card ≤ n := by exact_mod_cast (show 2*(B.card:ℝ) ≤ n by linarith)
  let v := (n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)
  have h2 : (n:ℝ)/2 ≤ v := by
    have h3 : (B.card:ℝ)/N n d ≤ 0.09 := (div_le_iff₀ hp).mpr hi
    have h4 := vacancy_short_lower hd (by positivity) h3
    rw [show (B.card:ℝ)/N n d/(d:ℝ) = B.card/n by unfold N; field_simp; ring] at h4
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h4) (Nat.cast_nonneg _)
    have h5 : 1/(d:ℝ) ≤ 0.001 := (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
      (by linarith [show (1000:ℝ) ≤ d by exact_mod_cast hd])
    change (2:ℝ)⁻¹ ≤ _
    rw [inv_eq_one_div]
    linarith [add_one_le_exp (-((B.card:ℝ)/N n d)-1/(d:ℝ))]
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h2
  refine (firstGood_failure ∅ B hn h1 hB hη hv).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,neg_le_neg_iff]
  change (n:ℝ)*η^2/16 ≤ (η*v)^2/(4*(v+η*v))
  have h3 : v+η*v ≤ 2*v := by linarith [mul_le_of_le_one_left hv.le he]
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 4)))
  rw [show (η*v)^2/(4*(2*v)) = v*η^2/8 by field_simp; ring]
  linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg η)]

def firstFamily (n d : ℕ) (J : ℝ) :=
  (range (⌊J*N n d⌋₊+1)).biUnion fun i => powersetCard i (univ : Finset (Fin n))

theorem first_family_mem (B : Finset (Fin n)) (hJ : 0 ≤ J) :
    B ∈ firstFamily n d J ↔ (B.card:ℝ) ≤ J*N n d := by
  simp [firstFamily,Nat.lt_succ_iff,Nat.le_floor_iff (by unfold N; positivity : 0 ≤ J*N n d)]

theorem first_family_size (hd : 0 < d) (hl : 0 ≤ L d) (hJ : 0 ≤ J) (hu : J ≤ 0.09) :
    ((firstFamily n d J).card:ℝ) ≤ exp (N n d*(1+J*L d)) := by
  have hp : 0 ≤ N n d := by unfold N; positivity
  have ht := Nat.floor_le (show 0 ≤ J*N n d by positivity)
  have hj : ⌊J*N n d⌋₊ ≤ n := Nat.cast_le (α:=ℝ) |>.mp
    (ht.trans ((mul_le_of_le_one_left hp (by linarith)).trans
      (div_le_self (by positivity) (by exact_mod_cast hd))))
  have hc := card_biUnion_le (s:=range (⌊J*N n d⌋₊+1))
    (t:=fun i => powersetCard i (univ : Finset (Fin n)))
  simp only [card_powersetCard,card_univ,Fintype.card_fin] at hc
  have h := truncated_exp hj hd (m:=0) (z:=1) zero_le_one
  simp only [one_pow,mul_one,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] at h
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_sum]
  exact h.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right ht hl]))
end
end Transition.Relaxed
