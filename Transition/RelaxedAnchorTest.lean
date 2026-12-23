import Transition.RelaxedAnchorMove
namespace Transition.Relaxed
open Real Finset
noncomputable section
open Classical
variable {n d m : ℕ} {α : ℝ}
variable (T : Finset (Fin n) → Pairing n d → Prop)

def pass (S : Finset (Fin n)) (p : Pairing n d) := noInternalPairs S p ∧ T S p

def passRate (m : ℕ) (α : ℝ) := ∀ S : Finset (Fin n), S.card = m →
    α * uniformFunctionPairingProb n d (noInternalPairs S) ≤
      uniformFunctionPairingProb n d (pass T S)

def passCount (m : ℕ) (p : Pairing n d) :=
  ∑ S ∈ powersetCard m univ, if pass T S p then (1:ℝ) else 0

def coexist (m : ℕ) (p : Pairing n d) :=
  ∃ S U : Finset (Fin n), S.card = m ∧ U.card = m ∧ pass T S p ∧ pass T U p ∧
    ((S ∩ U).card:ℝ) ≤ 2*((m:ℝ)/n)^2*n

def heavyPairs (m : ℕ) (p : Pairing n d) :=
  anchorPairs m (fun k => 2*((m:ℝ)/n)^2 ≤ (k:ℝ)/n) p

theorem pass_le (p : Pairing n d) (m : ℕ) : passCount T m p ≤ anchorCount m p := by
  refine sum_le_sum fun S _ => ?_
  split
  · rw [if_pos (show noInternalPairs S p from (‹pass T S p›).1)]
  · split <;> norm_num

theorem pass_mean (ht : passRate T m α) :
    α * anchorMean n d m ≤ pairAvg (passCount T m) := by
  simp only [anchorMean,pairAvg,passCount]
  rw [sum_comm,sum_comm (f:=fun p S => if pass T S p then (1:ℝ) else 0),sum_div,
    sum_div (f:=fun S => ∑ p : Pairing n d, if pass T S p then (1:ℝ) else 0),mul_sum]
  refine sum_le_sum fun S hS => ?_
  simpa only [pairingProb_as_mean] using ht S (mem_powersetCard.mp hS).2

theorem heavy_dominates (hn : 0 < n) (p : Pairing n d) (hf : ¬coexist T m p) :
    passCount T m p ^ 2 ≤ heavyPairs m p := by
  unfold passCount heavyPairs anchorPairs
  rw [sq,sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [mul_sum]
  refine sum_le_sum fun U hU => ?_
  by_cases h : pass T S p ∧ pass T U p
  · have h1 : 2*((m:ℝ)/n)^2 ≤ ((S ∩ U).card:ℝ)/n := by
      apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
      exact (lt_of_not_ge (fun h2 => hf ⟨S,U,(mem_powersetCard.mp hS).2,
        (mem_powersetCard.mp hU).2,h.1,h.2,h2⟩)).le
    rw [if_pos h.1,if_pos h.2,if_pos ⟨h1,h.1.1,h.2.1⟩,one_mul]
  · by_cases hs : pass T S p
    · rw [if_neg (fun hu => h ⟨hs,hu⟩),mul_zero]
      split <;> norm_num
    · rw [if_neg hs,zero_mul]
      split <;> norm_num

theorem pass_quadratic (hn : 0 < n) (p : Pairing n d) {D μ : ℝ} (hD : 0 ≤ D) (hμ : 0 ≤ μ)
    (hα : 0 ≤ α) :
    (4*α*D*μ) * passCount T m p ≤
      α^2 * anchorCount m p^2 + (2*D*μ)^2*(if coexist T m p then (1:ℝ) else 0) +
      4*D*heavyPairs m p + α^2*D*μ^2 := by
  split
  · have hp : 0 ≤ heavyPairs m p := by
      unfold heavyPairs anchorPairs
      apply sum_nonneg
      intro S _
      apply sum_nonneg
      intro U _
      split <;> norm_num
    linarith only [sq_nonneg (α*anchorCount m p-2*D*μ),
      mul_le_mul_of_nonneg_left (pass_le T p m) (by positivity : 0 ≤ 4*α*D*μ),
      mul_nonneg hD hp, mul_nonneg hD (sq_nonneg (α*μ))]
  · linarith only [mul_nonneg hD (sq_nonneg (α*μ-2*passCount T m p)),
      mul_le_mul_of_nonneg_left (heavy_dominates T hn p ‹_›) hD,
      mul_nonneg (sq_nonneg α) (sq_nonneg (anchorCount m p))]

end
end Transition.Relaxed
