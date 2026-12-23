import Transition.JointCounts
import Transition.RelaxedUnion
import Transition.GeometryRate

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d k : ℕ}

def smallTilt (n d k : ℕ) := Real.log ((n:ℝ)/k)/L d

theorem small_log_bounds (hd : 0 < d) (hl : 1 ≤ L d) (hk : 0 < k)
    (hk' : (k:ℝ) ≤ N n d) :
    L d ≤ Real.log ((n:ℝ)/k) ∧ Real.log n ≤ (k:ℝ)*Real.log ((n:ℝ)/k) ∧
      exp (smallTilt n d k) ≤ exp 1*((n:ℝ)/k/d) := by
  have hd' : (0:ℝ) < d := by positivity
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by positivity
  have hL : 0 < L d := by linarith
  have h₁ : (d:ℝ) ≤ (n:ℝ)/k := (le_div_iff₀ hk₀).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ hd').mp hk')
  have hx := hd'.trans_le h₁
  have h₂ : L d ≤ Real.log ((n:ℝ)/k) := Real.log_le_log hd' h₁
  refine ⟨h₂,?_,?_⟩
  · have he := Real.log_mul hx.ne' hk₀.ne'
    rw [div_mul_cancel₀ _ hk₀.ne'] at he
    linarith only [he,Real.log_le_sub_one_of_pos hk₀,
      mul_le_mul_of_nonneg_left (hl.trans h₂) (sub_nonneg.mpr hk₁)]
  · rw [← Real.exp_log (div_pos hx hd'),← exp_add,exp_le_exp,
      Real.log_div hx.ne' hd'.ne',← show L d = Real.log d from rfl]
    apply (div_le_iff₀ hL).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hl)]

theorem small_count_rate (hn : 0 < n) (hd : 0 < d) (hl : 1 ≤ L d) (hk : 0 < k)
    (hk' : (k:ℝ) ≤ N n d) :
    (n.choose k:ℝ) * exp ((exp (smallTilt n d k)-1)*(k:ℝ)^2/(2*N n d)
      - smallTilt n d k*(990*L d*k)/2) ≤ 1/(n:ℝ)^10 := by
  obtain ⟨hx,hh,he⟩ := small_log_bounds hd hl hk hk'
  have hd' : 0 < (d:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hk₀ : 0 < (k:ℝ) := by positivity
  have hL : 0 < L d := by linarith
  have hN : 0 < N n d := by unfold N; positivity
  have hm : (exp (smallTilt n d k)-1)*(k:ℝ)^2/(2*N n d) ≤ 2*k := by
    have hh₁ := he.trans (mul_le_mul_of_nonneg_right
      (by linarith [exp_one_lt_d9] : exp 1 ≤ 4) (by positivity))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((sub_le_self _ zero_le_one).trans hh₁) (sq_nonneg _)) (by positivity : 0 ≤ 2*N n d)).trans_eq ?_
    unfold N
    field_simp
    ring
  have hq : smallTilt n d k*(990*L d*k)/2 =
      495*(k:ℝ)*Real.log ((n:ℝ)/k) := by
    unfold smallTilt
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_right (Relaxed.binomial_tilt n k
    (div_pos hk₀ hn')) (exp_pos _).le).trans ?_
  rw [← exp_add,mul_div_cancel₀ _ hn'.ne',hq,
    show 1/(n:ℝ)^10 = exp (-(10*Real.log n)) by rw [exp_neg,
      show (10:ℝ)=(10:ℕ) by norm_num,exp_nat_mul,Real.exp_log hn',one_div],
    exp_le_exp,show Real.log ((k:ℝ)/n) = -Real.log ((n:ℝ)/k) by
      rw [← Real.log_inv,inv_div]]
  linarith only [hm,hh,hk₀,mul_le_mul_of_nonneg_left (hl.trans hx) hk₀.le]

def smallBad (d : ℕ) (S : Finset (Fin n)) (p : Pairing n d) :=
  990*L d*S.card < ((matchedStubs S S p).card:ℝ)

theorem small_tail (hn : 0 < n) (hd : 0 < d) (hl : 1 ≤ L d) (he : Even (n*d))
    (S : Finset (Fin n)) (hk : 0 < S.card) (hk' : (S.card:ℝ) ≤ N n d) :
    uniformFunctionPairingProb n d (smallBad d S) ≤
      ((n:ℝ)*d+1)^3 * exp ((exp (smallTilt n d S.card)-1)*(S.card:ℝ)^2/(2*N n d)
        - smallTilt n d S.card*(990*L d*S.card)/2) := by
  let t := smallTilt n d S.card
  have hL : 0 < L d := by linarith
  have ht : 0 ≤ t := div_nonneg (hL.le.trans (small_log_bounds hd hl hk hk').1) hL.le
  let F (p : Pairing n d) := exp (t*((matchedStubs S S p).card:ℝ)/2)
  let a := t*(990*L d*S.card)/2
  have hm := joint_mgf S ∅ (by simp) t 0 hn hd he
  simp only [zero_mul,add_zero,card_empty,Nat.cast_zero,mul_zero,zero_div] at hm
  refine (pairingProb_mono (test':=fun p => exp a ≤ F p) ?_).trans ?_
  · intro p hp
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_lt hp) ht) (by norm_num))
  · refine (pairingProb_markov F (fun _ => (exp_pos _).le) (exp_pos _)).trans ?_
    refine (div_le_div_of_nonneg_right hm (exp_pos a).le).trans_eq ?_
    rw [mul_div_assoc,← exp_sub]

def smallSizes (n d : ℕ) :=
  (range (n+1)).filter (fun k : ℕ => 0 < k ∧ (k:ℝ) ≤ N n d)

def smallFailure (d n : ℕ) (p : Pairing n d) :=
  ∃ k ∈ smallSizes n d, ∃ S ∈ powersetCard k univ, smallBad d S p

set_option maxHeartbeats 900000 in
theorem small_union (hn : 0 < n) (hd : 0 < d) (hl : 1 ≤ L d) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (smallFailure d n) ≤
      ((n:ℝ)+1)*(((n:ℝ)*d+1)^3*(1/(n:ℝ)^10)) := by
  let B := ((n:ℝ)*d+1)^3
  have hB : 0 ≤ B := by unfold B; positivity
  refine (Relaxed.union_prob (smallSizes n d) (fun k p =>
    ∃ S ∈ powersetCard k univ, smallBad d S p)
    (q:=B*(1/(n:ℝ)^10)) ?_).trans ?_
  · intro k hk
    obtain ⟨hk₀,hk'⟩ := (mem_filter.mp hk).2
    let X := (exp (smallTilt n d k)-1)*(k:ℝ)^2/(2*N n d)
      - smallTilt n d k*(990*L d*k)/2
    refine (Relaxed.union_prob (powersetCard k (univ : Finset (Fin n))) (smallBad d)
      (q:=B*exp X) ?_).trans ?_
    · intro S hS
      have eh := (mem_powersetCard.mp hS).2
      unfold X
      rw [← eh]
      exact small_tail hn hd hl he S (eh.symm ▸ hk₀) (by rw [eh]; exact hk')
    · rw [card_powersetCard,card_univ,Fintype.card_fin,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (small_count_rate hn hd hl hk₀ hk') hB
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold smallSizes
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans_eq ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]

end
end Transition
#print axioms Transition.small_union

