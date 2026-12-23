import Transition.GeometryVacancyUnion

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {C : Type} [Fintype C]

theorem palette_bound {j : ℕ} (hj : j ≤ n) (hd : 0 < d) (hc : Fintype.card C ≤ d^5) :
    (∑ i ∈ range (j+1), (n.choose i:ℝ) * (Fintype.card C:ℝ)^i) ≤
      exp (6*L d*j+N n d) := by
  have ht := Relaxed.truncated_exp (m:=0) hj hd (z:=1) zero_le_one
  rw [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero,one_mul] at ht
  have hd' : (1:ℝ) ≤ (d:ℝ)^5 := one_le_pow₀ (by exact_mod_cast hd)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ht (pow_nonneg
    (zero_le_one.trans hd') j)).trans_eq ?_)
  · rw [sum_mul]
    refine sum_le_sum (fun i hi => ?_)
    rw [one_pow,mul_one]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _)
      (show (Fintype.card C:ℝ) ≤ (d:ℝ)^5 by exact_mod_cast hc) i).trans
      (pow_le_pow_right₀ hd' (Nat.le_of_lt_succ (mem_range.mp hi)))) (Nat.cast_nonneg _)
  · rw [show 6*L d*j+N n d = j*L d+N n d+j*(5*L d) by ring, exp_add _ (j*(5*L d)),exp_nat_mul,
        show (5:ℝ) = (5:ℕ) by norm_num,exp_nat_mul,L,exp_log (by positivity)]

theorem degree_decay (d k : ℕ) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)*d+1)^k * exp (-a*n) ≤ ε := by
  have h : Tendsto (fun n : ℕ => ((d:ℝ)+1)^k * ((n:ℝ)^k * exp (-a*n))) atTop (nhds 0) := by
    have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k a ha).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_zero]
      using (tendsto_const_nhds (x:=((d:ℝ)+1)^k)).mul hx
  filter_upwards [h.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)] with n hh hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ hh.le
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (exp_nonneg _)

def gridControl (c : ℝ) (blank : C)
    (E : Finset (Fin n) → (Fin n → C) → Graph n → Prop) (G : Graph n) :=
  ∀ H, (H.card:ℝ) ≤ c*n → ∀ f, (∀ i ∉ H, f i = blank) → E H f G

theorem whp_support {c r : ℝ} (hd : 0 < d) (hc : Fintype.card C ≤ d^5)
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hr : 6*L d*c+1/d < r)
    (blank : C) (E : ∀ n, Finset (Fin n) → (Fin n → C) → Graph n → Prop)
    (h : ∀ n : ℕ, 0 < n → ∀ H, (H.card:ℝ) ≤ c*n → ∀ f, (∀ i ∉ H, f i = blank) →
      simpleAndFailureProbability d n (E n H f) ≤
        ((n:ℝ)*d+1)^Fintype.card C * (2*exp (-r*n))) :
    WithHighProbabilityDegree d (fun n => gridControl c blank (E n)) := by
  intro ε hε
  obtain ⟨α,hα,hs⟩ := simplicityInput_proved d
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hs.and
    (degree_decay d (Fintype.card C) (sub_pos.mpr hr) (by positivity : 0 < α*ε/2)))
  refine ⟨m,fun n hn he hdn => ?_⟩
  have hn₀ : 0 < n := hd.trans hdn
  let j := ⌊c*n⌋₊
  have hj : (j:ℝ) ≤ c*n := Nat.floor_le (by positivity)
  have hj' : j ≤ n := Nat.cast_le (α:=ℝ) |>.mp (hj.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hc₁.le))
  have hg : gridControl c blank (E n) = supportedControl j blank (E n) := by
    funext G
    simp only [gridControl,supportedControl,j,Nat.le_floor_iff (by positivity : 0 ≤ c*n)]
  change 1-ε ≤ uniformProb d n (gridControl c blank (E n))
  rw [hg]
  refine regularGraph_probability_of_pairing d n _ α ε hα hε.le
    ((function_simplicity_eq n d) ▸ (hm n hn).1 he) ?_
  refine (union_support blank (E n) (fun H hH => h n hn₀ H
    ((Nat.cast_le.mpr hH).trans hj))).trans ?_
  refine (mul_le_mul_of_nonneg_right (palette_bound hj' hd hc) (by positivity)).trans ?_
  have hL : 0 ≤ L d := log_nonneg (by exact_mod_cast hd)
  have h₁ : 6*L d*j+N n d+-r*n ≤ -(r-(6*L d*c+1/d))*n := by
    unfold N
    simp only [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 6*L d)]
  rw [show exp (6*L d*j+N n d) * (((n:ℝ)*d+1)^Fintype.card C * (2*exp (-r*n))) =
      2 * (((n:ℝ)*d+1)^Fintype.card C * exp (6*L d*j+N n d+-r*n)) by rw [exp_add _ (-r*n)]; ring]
  have h₂ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁)
    (by positivity : 0 ≤ ((n:ℝ)*d+1)^Fintype.card C)).trans (hm n hn).2
  linarith only [h₂]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.whp_support


