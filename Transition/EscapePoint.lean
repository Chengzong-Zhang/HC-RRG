import Transition.EscapeFixed

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d : ℕ} (S B : Finset (Fin n))

def target (p : Pairing n d) (D : Test d) (θ δ : ℝ) :=
  (n:ℝ)*exp (-(B.card:ℝ)/N n d)*exp (-θ*((remaining S B p).card/N n d)) *
    (stars S (pigment B p) D θ-δ)

def pointFail (D : Test d) (θ : ℝ) (p : Pairing n d) :=
  birth S B p D θ < target S B p D θ (20*L d*z d)

def pointBound (d n : ℕ) := ((n:ℝ)*d+1)^(d+2)*exp (-lossRate d*n)

theorem birth_nonneg (p : Pairing n d) (D : Test d) {θ : ℝ} (hθ : 0 ≤ θ)
    (ht : θ ≤ 1) : 0 ≤ birth S B p D θ :=
  sum_nonneg fun _ _ => score_nonneg _ _ _ (fun c => (loss_bounds hθ ht c).1) _

theorem fail_bound (r : BirthDegree d) (hn : 0 < n) (e : Eligible S B d)
    (D : Test d) {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1)
    (p : Pairing n d) (hp : noInternalPairs S p)
    (hg : firstGood B true (z d) (observe S B true p))
    (q : ExposureAndIndependent S B true p) (hf : pointFail S B D θ q.val) :
    birth S B q.val D θ ≤ (candidateVertices S B true p).card *
      (birthMean S B p θ * (stars S (pigment B p) D θ - 2*(L d)^2/d - z d)) := by
  have hL : 1 ≤ L d := by linarith [r.hL]
  have hR : remaining S B q.val = remaining S B p := by
    rw [← residual_eq S B true q.val,← residual_eq S B true p,q.property.1]
  unfold pointFail target at hf
  rw [hR,pigment_exposure S B p q] at hf
  have hpos : 0 < stars S (pigment B p) D θ-20*L d*z d :=
    pos_of_mul_pos_right ((birth_nonneg S B q.val D hθ ht).trans_lt hf) (by positivity)
  exact hf.le.trans (fixed_compare (by positivity) (by positivity)
    (Eligible.M S B r hn e p hg).1 (Eligible.mean S B r hn e p hp hθ ht)
    (star_bounds S hn r.hd hL e.hS D _ hθ ht) hL (exp_nonneg _) r.small
    (r.free_le (by norm_num)) hpos)

theorem prob_one (E : Pairing n d → Prop) : uniformFunctionPairingProb n d E ≤ 1 := by
  unfold uniformFunctionPairingProb
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

theorem exposed_bad (r : BirthDegree d) (hn : 0 < n) (e : Eligible S B d)
    (D : Test d) {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 21/41) :
    uniformFunctionPairingProb n d (fun p => noInternalPairs S p ∧
      firstGood B true (z d) (observe S B true p) ∧ pointFail S B D θ p) ≤ pointBound d n := by
  have hL : 1 ≤ L d := by linarith [r.hL]
  have hz : 0 ≤ z d := exp_nonneg _
  have hq : 0 ≤ pointBound d n := by unfold pointBound; positivity
  refine (paired_fiber S B (firstGood B true (z d)) (pointFail S B D θ) hq ?_).trans
    (mul_le_of_le_one_right hq (prob_one _))
  intro p hp hg
  refine le_trans ?_ ((birth_tail S B p e.disj hp hn r.hd hL r.hdL e.hS e.hB D hθ ht hz).trans ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro q _
    split_ifs with h h' <;> norm_num
    exact (h' (fail_bound S B r hn e D hθ (by linarith) p hp hg q h)).elim
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    have hR : 0 ≤ birthRate d (z d) := by unfold birthRate scoreVar; positivity
    linarith only [mul_le_mul_of_nonneg_right (Eligible.M S B r hn e p hg).2 hR,
      mul_le_mul_of_nonneg_right r.risk_pay (Nat.cast_nonneg (α:=ℝ) n)]

theorem first_bad (r : BirthDegree d) (hn : 0 < n) (e : Eligible S B d) :
    uniformFunctionPairingProb n d (fun p => noInternalPairs B p ∧
      ¬firstGood B true (z d) (observe S B true p)) ≤ 2*pointBound d n := by
  have hb := Eligible.small S B r hn e
  have hm := (Eligible.mass S B r hn e).2.2
  have hv : 0 < volume B d := lt_of_lt_of_le (by unfold base; positivity) hm
  have hz : 0 < z d := exp_pos _
  refine (firstGood_failure S B hn r.hd (by omega) hz hv).trans ?_
  unfold pointBound
  conv_rhs => rw [← mul_assoc]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (show 1 ≤ (n:ℝ)*d+1 by simp; positivity) (show d+2 ≠ 0 by omega)) (by norm_num)) (exp_le_exp.mpr ?_)
    (exp_nonneg _) (by positivity)
  let v := volume B d
  change -((z d*v)^2/(4*(v+z d*v))) ≤ -lossRate d*n
  rw [neg_mul,neg_le_neg_iff]
  have hp : 0 < v := hv
  have h₁ : lossRate d*n ≤ v*(z d)^2/8 := by
    refine (mul_le_mul_of_nonneg_right r.head_pay (Nat.cast_nonneg _)).trans ?_
    unfold v
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (z d))]
  refine h₁.trans ?_
  apply (le_div_iff₀ (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right (show z d ≤ 1 by linarith [r.small])
    (show 0 ≤ v^2*z d^2 by positivity)
  linarith only [hh]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.exposed_bad
#print axioms Transition.EscapeMarks.first_bad
