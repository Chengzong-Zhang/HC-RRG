import Transition.GeometryLemma
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}

def Joint (d : ℕ) (t u e : ℝ) :=
  t^2/2 + 0.999*t*u - log 1000*e ≤
    t*log (exp 1*d/t)+u*log (exp 1*d/u)+1/d

def JointEvent (d n : ℕ) (G : Graph n) :=
  ∀ S T : Finset (Fin n), Disjoint S T → cutCount G S S = 0 →
    Joint d (S.card/N n d) (T.card/N n d) (cutCount G S T/N n d)

def score (d : ℕ) (t : ℝ) := -log (1+d*t^2)

theorem score_control (hd : 0 < d) (t : ℝ) :
    score d t ≤ 0 ∧ exp (score d t)*t^2/2 ≤ 1/(2*(d:ℝ)) := by
  have hz : 0 ≤ (d:ℝ)*t^2 := by positivity
  unfold score
  refine ⟨neg_nonpos.mpr (log_nonneg (by linarith)),?_⟩
  rw [exp_neg,exp_log (by positivity)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def penalty (n d i j k : ℕ) :=
  (exp (score d (i/N n d))-1)*(i:ℝ)^2/(2*N n d)-0.999*i*j/N n d+log 1000*k

def bad (d : ℕ) (k : ℕ) (S T : Finset (Fin n)) (p : Pairing n d) :=
  (matchedStubs S S p).card ≤ 0 ∧ ((matchedStubs S T p).card:ℝ) ≤ k

theorem pair (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (k : ℕ)
    (h : Disjoint S T) :
    uniformFunctionPairingProb n d (bad d k S T) ≤
      ((n:ℝ)*d+1)^3 * exp (penalty n d S.card T.card k) := by
  refine (pairingProb_joint_le S T h hn hd he (score_control hd (S.card/N n d)).1
    (neg_nonpos.mpr (log_nonneg (by norm_num : (1:ℝ) ≤ 1000))) 0 k).trans_eq ?_
  rw [exp_neg (log 1000),exp_log (by norm_num : (0:ℝ) < 1000),Nat.cast_zero,penalty]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
theorem combined (hn : 0 < n) (hd : 0 < d) (i j k : ℕ)
    (hf : ¬Joint d (i/N n d) (j/N n d) (k/N n d)) :
    (n.choose i:ℝ)*n.choose j * exp (penalty n d i j k) ≤
      exp (-(1/(2*(d:ℝ)^2))*n) := by
  have hN : 0 < N n d := by unfold N; positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hh := (score_control hd (i/N n d)).2
  have h₀ := lt_of_not_ge hf
  have h₁ : (i/N n d)*log (exp 1*d/(i/N n d))+(j/N n d)*log (exp 1*d/(j/N n d))+
      ((exp (score d (i/N n d))-1)*(i/N n d)^2/2-
        0.999*(i/N n d)*(j/N n d)+log 1000*(k/N n d)) ≤ -(1/(2*(d:ℝ))) := by
    rw [show 1/(2*(d:ℝ)) = 1/d/2 by ring] at hh ⊢
    linarith only [hh,h₀]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (joint_binomial hn hd i)
    (joint_binomial hn hd j) (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h₁ hN.le).trans_eq ?_)
  · rw [mul_add,mul_add,penalty]
    congr 1
    field_simp
    ring
  · unfold N
    ring

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.pair
#print axioms Transition.Field.Fine.combined

