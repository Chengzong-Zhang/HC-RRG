import Transition.EscapeDegree

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter
variable {n d : ℕ} (S B : Finset (Fin n))

structure Eligible (S B : Finset (Fin n)) (d : ℕ) : Prop where
  disj : Disjoint S B
  hS : (S.card:ℝ) ≤ 2*L d*N n d
  hB : (B.card:ℝ) ≤ 0.02*L d*N n d

theorem Eligible.small (r : BirthDegree d) (hn : 0 < n) (e : Eligible S B d) :
    S.card+2*B.card < n := by
  have hl := r.hL
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have hs : (S.card:ℝ)+2*B.card ≤ 3*L d*N n d := by
    linarith only [e.hS,e.hB,mul_nonneg (by linarith : 0 ≤ L d) hN.le]
  have ht : (S.card:ℝ)+2*B.card < n := by
    refine hs.trans_lt ?_
    rw [show 3*L d*N n d = 3*L d/d*n by unfold N; ring]
    exact mul_lt_of_lt_one_left (by positivity) (by linarith [r.hdL])
  exact_mod_cast ht

theorem BirthDegree.free_le (r : BirthDegree d) {b : ℝ} (hb : b ≤ 44) :
    b*L d^2/d ≤ z d :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    (Nat.cast_nonneg _)).trans r.free

theorem Eligible.mass (r : BirthDegree d) (hn : 0 < n) (e : Eligible S B d) :
    base d*n ≤ (n:ℝ)*exp (-(B.card:ℝ)/N n d) ∧
    (S.card:ℝ) ≤ z d*((n:ℝ)*exp (-(B.card:ℝ)/N n d)) ∧
    base d/2*n ≤ volume B d := by
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have hl : 1 ≤ L d := by linarith [r.hL]
  have hb : base d*n ≤ (n:ℝ)*exp (-(B.card:ℝ)/N n d) := by
    rw [mul_comm (base d),neg_div]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [(div_le_iff₀ hN).mpr e.hB])) (Nat.cast_nonneg _)
  refine ⟨hb,e.hS.trans ?_,?_⟩
  · rw [show 2*L d*N n d = 2*L d/d*n by unfold N; ring]
    exact (mul_le_mul_of_nonneg_right r.mass (Nat.cast_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (exp_nonneg _))
  · refine le_trans ?_ (volume_lower B hn hd hl r.hdL e.hB (r.free_le (by norm_num)))
    rw [show base d/2*n = 1/2*(base d*n) by ring]
    exact mul_le_mul (by linarith [r.small]) hb (by unfold base; positivity) (by linarith [r.small])

theorem Eligible.M (r : BirthDegree d) (hn : 0 < n) (e : Eligible S B d) (p : Pairing n d)
    (hg : firstGood B true (z d) (observe S B true p)) :
    (1-3*z d)*((n:ℝ)*exp (-(B.card:ℝ)/N n d)) ≤ (candidateVertices S B true p).card ∧
    base d/2*n ≤ (candidateVertices S B true p).card := by
  have hl : 1 ≤ L d := by linarith [r.hL]
  have ht := Eligible.mass S B r hn e
  have hm := long_candidates S B p (ζ:=z d) (exp_nonneg _) r.small
    (volume_lower B hn r.hd hl r.hdL e.hB (r.free_le (by norm_num))) ht.2.1 hg
  refine ⟨hm,le_trans ?_ hm⟩
  rw [show base d/2*n = 1/2*(base d*n) by ring]
  exact mul_le_mul (by linarith [r.small]) ht.1 (by unfold base; positivity) (by linarith [r.small])

theorem Eligible.mean (r : BirthDegree d) (hn : 0 < n) (e : Eligible S B d) (p : Pairing n d)
    (hp : noInternalPairs S p) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (1-z d)*exp (-θ*((remaining S B p).card/N n d)) ≤ birthMean S B p θ := by
  have hl : 1 ≤ L d := by linarith [r.hL]
  haveI := pool_nonempty S B p e.disj hn r.hd hl r.hdL e.hS e.hB
  have h := rate_control S B p e.disj hn r.hd hl r.hdL e.hS e.hB
    (exposurePartnerMap S B true p hp ⟨p,rfl,hp⟩)
  have ht := insertionMean_lower S B true p (β:=1-θ) (by linarith) (by linarith)
    h.1 (h.2.2.1.trans r.free)
    (poolMarkRate_ge S B true p e.disj hn r.hd (Eligible.small S B r hn e))
  simpa only [insertionMean,sub_sub_cancel,birthMean] using ht

theorem fixed_compare {u v M μ T b L ζ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : (1-3*ζ)*u ≤ M) (hm : (1-ζ)*v ≤ μ)
    (hT : T ≤ 3*L) (hl : 1 ≤ L) (hz : 0 ≤ ζ) (hz' : ζ ≤ 0.1)
    (hb : b ≤ ζ) (ht : 0 < T-20*L*ζ) :
    u*v*(T-20*L*ζ) ≤ M*(μ*(T-b-ζ)) := by
  have h₁ : 0 ≤ 1-ζ := by linarith
  have h₂ : 0 ≤ 1-3*ζ := by linarith
  have h₃ : 0 ≤ T-b-ζ := by linarith [mul_le_mul_of_nonneg_right hl hz]
  refine le_trans ?_ (mul_le_mul hM (mul_le_mul_of_nonneg_right hm h₃)
    (mul_nonneg (mul_nonneg h₁ hv) h₃) ((mul_nonneg h₂ hu).trans hM))
  have ha : T-20*L*ζ ≤ (1-3*ζ)*(1-ζ)*(T-b-ζ) := by
    have h₄ : 0 ≤ T-2*ζ := by linarith [mul_le_mul_of_nonneg_right hl hz]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith : T-2*ζ ≤ T-b-ζ)
      (mul_nonneg h₂ h₁))
    linarith only [mul_nonneg (sq_nonneg ζ) h₄,sq_nonneg ζ,
      mul_le_mul_of_nonneg_right hT hz,mul_le_mul_of_nonneg_right hl hz,hz]
  exact (mul_le_mul_of_nonneg_left ha (mul_nonneg hu hv)).trans_eq (by ring)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.Eligible.mean
#print axioms Transition.EscapeMarks.fixed_compare
