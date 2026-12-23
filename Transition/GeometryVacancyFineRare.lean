import Transition.GeometryVacancyFineSparseUnion
namespace Transition.Field.Fine.Sparse
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}

theorem log_five : log 5 ≤ 1.63 := by
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 5),
      show (1.63:ℝ) = (128:ℕ)*(1.63/128:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num : (5:ℝ) ≤ (1.63/128+1)^128)
    (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)

theorem entropy (hd : 0 < d) {t : ℝ} (ht : 1 ≤ t) :
    log (exp 1*d/t) ≤ 1+L d := by
  have hp : 0 < t := by linarith
  rw [log_div (by positivity) hp.ne',log_mul (by positivity) (by positivity),log_exp,L]
  exact sub_le_self _ (log_nonneg ht)

theorem bound (hd : 0 < d) (hL : 10000 ≤ L d) {t u e : ℝ}
    (h : Joint d t u e) (ht : 1.9992*L d ≤ t) (ht' : t ≤ 3*L d)
    (he : e ≤ 0.36*L d*u) : u ≤ L d^4 := by
  by_contra! hu
  have h₁ : 1 ≤ u := (one_le_pow₀ (by linarith : 1 ≤ L d) (n:=4)).trans hu.le
  have h₂ : 1 ≤ t := by linarith
  have h₃ : 100000000*L d^2 ≤ u := by
    have hl : 100000000 ≤ L d^2 := by nlinarith
    exact le_trans ((mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans_eq (by ring)) hu.le
  have h₅ : log 5*e ≤ 1.63*(0.36*L d*u) :=
    (mul_le_mul_of_nonneg_left he (log_nonneg (by norm_num))).trans
      (mul_le_mul_of_nonneg_right log_five (mul_nonneg (by linarith) (by linarith)))
  have h₆ : 1/(d:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hd)
  have h₇ := mul_le_mul_of_nonneg_left (entropy hd h₂) (by linarith : 0 ≤ t)
  have h₈ := mul_le_mul_of_nonneg_left (entropy hd h₁) (by linarith : 0 ≤ u)
  have h₉ := mul_le_mul_of_nonneg_right ht' (by linarith : 0 ≤ L d)
  have h₁₀ := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ u)
  have h₁₁ := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ u)
  have h₁₂ : L d ≤ L d^2 := by nlinarith
  unfold Joint at h
  linarith only [h,h₃,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,ht',hL]

def degree (G : Graph n) (S : Finset (Fin n)) (i : Fin n) :=
  ∑ j ∈ S, adjacencyEntry G i j

def Exceptional (d n : ℕ) (G : Graph n) :=
  ∀ S : Finset (Fin n), 1.9992*L d ≤ S.card/N n d → S.card/N n d ≤ 3*L d →
  ((univ.filter (fun i => i ∉ S ∧ degree G S i < 0.36*L d)).card:ℝ) ≤ L d^4*N n d

theorem exceptional (hd : 0 < d) (hL : 10000 ≤ L d) (hn : 0 < n)
    (h : JointEvent d n G) : Exceptional d n G := by
  intro S h₁ h₂
  let T := univ.filter (fun i => i ∉ S ∧ degree G S i < 0.36*L d)
  have hN : 0 < N n d := by unfold N; positivity
  have hdj : Disjoint S T := disjoint_left.mpr fun _ hs ht => (mem_filter.mp ht).2.1 hs
  apply (div_le_iff₀ hN).mp
  apply bound hd hL (h S T hdj) h₁ h₂
  rw [cutCount,sum_comm,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (sum_le_sum (g:=fun _ => 0.36*L d) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])
  intro i hi
  have h₃ := (mem_filter.mp hi).2.2
  simp only [degree,adjacencyEntry,G.adj_comm i] at h₃
  exact h₃.le

theorem exceptional_whp (hd : 0 < d) (hL : 10000 ≤ L d) :
    WithHighProbabilityDegree d (Exceptional d) := by
  exact whp_pair (joint_whp hd) (joint_whp hd)
    (fun _ hn _ h _ => exceptional hd hL (hd.trans hn) h)

end
end Transition.Field.Fine.Sparse
#print axioms Transition.Field.Fine.Sparse.exceptional_whp
