import Transition.BranchHeapStep
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Transition.BranchHeap

open Filter Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

private def degree (b : ℕ) : ℝ := ((b + 1 : ℕ) : ℝ)
private def logarithm (b : ℕ) : ℝ := log (degree b)

private theorem degree_pos (b : ℕ) : 0 < degree b := by
  unfold degree
  positivity

private theorem logarithm_tendsto : Tendsto logarithm atTop atTop := by
  have hd : Tendsto degree atTop atTop := by
    unfold degree
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_log_atTop.comp hd

private theorem log_pow_div (a : ℕ) :
    Tendsto (fun b => logarithm b ^ a / degree b) atTop (𝓝 0) := by
  have hd : Tendsto degree atTop atTop := by
    unfold degree
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h := ((isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp hd
  simpa only [Function.comp_def, rpow_natCast, rpow_one] using h

private theorem branch_probability_bounds (b : ℕ) {l q : ℝ}
    (hL : 2 ≤ logarithm b) (hsmall : logarithm b / degree b ≤ 1/2)
    (hl : 0 < l) (hlu : l ≤ 1.05) (hq : 0 < q) (hqu : q < 1)
    (he : l*(1-q)^(b+1) = q) (hlow : 1 / logarithm b ^ 2 ≤ l) :
    q ≤ logarithm b / degree b ∧
    (1 - logarithm b / degree b) * (logarithm b - 3 * log (logarithm b)) ≤ degree b * q ∧
    (1-q)^b ≤ 2 * logarithm b^3 / degree b := by
  have hd := degree_pos b
  have hLp : 0 < logarithm b := by linarith
  have hq₁ : 0 < 1 - q := by linarith
  have hqexp : q ≤ 1.05 * exp (-(degree b * q)) := by
    have hp := pow_le_pow_left₀ hq₁.le (by linarith only [add_one_le_exp (-q)] :
      1-q ≤ exp (-q)) (b+1)
    rw [← exp_nat_mul, mul_neg] at hp
    conv_lhs => rw [← he]
    simpa only [degree] using mul_le_mul hlu hp (pow_nonneg hq₁.le _) (by norm_num : (0 : ℝ) ≤ 1.05)
  have hupper : q ≤ logarithm b / degree b := by
    by_contra! h
    have hqL := (div_lt_iff₀ hd).mp h
    have hE : exp (-(degree b * q)) ≤ exp (-(logarithm b)) :=
      exp_le_exp.mpr (by linarith only [hqL])
    rw [exp_neg (logarithm b), logarithm, exp_log hd] at hE
    have hq' : q * degree b ≤ 1.05 := (le_div_iff₀ hd).mp <| by
      rw [div_eq_mul_inv]
      exact hqexp.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
    linarith only [hL, hqL, hq']
  have hLogq : log q ≤ log (logarithm b) - logarithm b := by
    have h := log_le_log hq hupper
    rw [log_div hLp.ne' hd.ne'] at h
    exact h
  have hLogl : -(2 * log (logarithm b)) ≤ log l := by
    have h := log_le_log (by positivity : 0 < 1 / logarithm b^2) hlow
    rw [one_div, log_inv, log_pow] at h
    simpa using h
  have hloghe := congrArg log he
  rw [log_mul hl.ne' (pow_ne_zero _ hq₁.ne'), log_pow] at hloghe
  change log l + degree b * log (1-q) = log q at hloghe
  have hlogneg : -log (1-q) ≤ q / (1-q) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hq₁)
    rw [log_inv] at h
    refine h.trans_eq ?_
    rw [inv_eq_one_div]
    field_simp [hq₁.ne']
  have hlow' : logarithm b - 3*log (logarithm b) ≤ degree b * q / (1-q) := by
    rw [mul_div_assoc]
    linarith only [hloghe, hLogl, hLogq, mul_le_mul_of_nonneg_left hlogneg hd.le]
  have hlo₀ : (logarithm b - 3 * log (logarithm b)) * (1-q) ≤ degree b*q :=
    (le_div_iff₀ hq₁).mp hlow'
  refine ⟨hupper, ?_, ?_⟩
  · by_cases h : 0 ≤ logarithm b - 3 * log (logarithm b)
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hupper 1) h).trans hlo₀
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hsmall]) (le_of_not_ge h)).trans
        (mul_nonneg hd.le hq.le)
  have ha : (1-q)^b = q / (l*(1-q)) := by
    apply (eq_div_iff (mul_pos hl hq₁).ne').mpr
    rw [pow_succ] at he
    linarith only [show (1-q)^b * (l*(1-q)) = l*((1-q)^b*(1-q)) by ring, he]
  have hden : (1 / logarithm b^2) * (1/2) ≤ l * (1-q) :=
    mul_le_mul hlow (by linarith only [hupper.trans hsmall]) (by norm_num) hl.le
  rw [ha]
  refine (div_le_div₀ (hq.le.trans hupper) hupper (by positivity) hden).trans_eq ?_
  field_simp [hLp.ne', hd.ne']
  ring

private theorem traceStep_mono {r r' q q' a a' l l' δ R R' : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ r') (hq : 0 ≤ q) (hqq : q ≤ q')
    (haa : a ≤ a') (hl : 0 ≤ l) (hll : l ≤ l') (hδ : 0 < δ)
    (hR : 0 ≤ R) (hRR : R ≤ R') :
    traceStep r q a l δ R ≤ traceStep r' q' a' l' δ R' := by
  unfold traceStep
  have ht : 4*q + l*R ≤ 4*q' + l'*R' :=
    add_le_add (mul_le_mul_of_nonneg_left hqq (by norm_num)) (mul_le_mul hll hRR hR (hl.trans hll))
  have hu : (1+δ)+2*(1+1/δ)*(4*q+l*R) ≤ (1+δ)+2*(1+1/δ)*(4*q'+l'*R') :=
    add_le_add_left (mul_le_mul_of_nonneg_left ht (by positivity)) _
  have hr' := hr.trans hrr
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hrr (by positivity)) hu
    (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left haa (by positivity))

theorem trace_asymptotic : TraceAsymptotic := by
  intro ε hε
  have ht : Tendsto (fun t : ℝ => (1+t)^3) (𝓝[>] 0) (𝓝 1) := by
    have ht' : Continuous (fun t : ℝ => (1+t)^3) := by fun_prop
    simpa only [add_zero, one_pow] using (ht'.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨δ,hδ,hδε⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and (ht.eventually
    (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith)))).exists
  change (0:ℝ) < δ at hδ
  let Q b := logarithm b / degree b
  let A b := 2 * logarithm b ^ 3 / degree b
  let P b := (1-Q b) * (1-3 * (log (logarithm b) / logarithm b))
  let R b := (1+δ) / logarithm b
  have hQ : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q, pow_one] using log_pow_div 1
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [A, ← mul_div_assoc, mul_zero] using (log_pow_div 3).const_mul 2
  have hAP : Tendsto (fun b => logarithm b * A b) atTop (𝓝 0) := by
    convert (log_pow_div 4).const_mul (2:ℝ) using 1
    · funext b
      unfold A
      ring
    · simp
  have hP : Tendsto P atTop (𝓝 1) := by
    have hl := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logarithm_tendsto
    have hl' := (tendsto_const_nhds (x := (1:ℝ))).sub (hl.const_mul (3:ℝ))
    simpa only [P, Function.comp_def, mul_zero, sub_zero, one_mul] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub hQ).mul hl'
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R, div_eq_mul_inv, mul_zero] using logarithm_tendsto.inv_tendsto_atTop.const_mul (1+δ)
  have hInv := logarithm_tendsto.inv_tendsto_atTop
  let U b := 1/(P b) + 3*(logarithm b)⁻¹/(P b)^2
  have hU : Tendsto U atTop (𝓝 1) := by
    have hp2 : Tendsto (fun b => (P b)^2) atTop (𝓝 ((1:ℝ)^2)) := hP.pow 2
    have hd := (hInv.const_mul (3:ℝ)).div hp2 (by norm_num)
    simpa only [U, one_div, mul_zero, zero_div, inv_one, add_zero, one_pow] using
      (hP.inv₀ one_ne_zero).add hd
  let C b := traceStep (R b) (Q b) (A b) 1.05 1 4
  have hC : Tendsto C atTop (𝓝 0) := by
    unfold C traceStep
    have hB := (((hQ.const_mul (4:ℝ)).add_const (1.05*4)).const_mul
      (2*(1+1/1))).const_add (1+1)
    simpa only [mul_zero, zero_mul, zero_add, add_zero] using
      ((hR.const_mul (1+1:ℝ)).mul hB).add (hA.const_mul (4*(1+1/1)))
  let V b := (1+δ)^2*((1+δ)+2*(1+1/δ)*(4*Q b+1.05*C b)) + 4*(1+1/δ)*(logarithm b*A b)
  have hV : Tendsto V atTop (𝓝 ((1+δ)^3)) := by
    have h₁ := ((hQ.const_mul (4:ℝ)).add (hC.const_mul (1.05:ℝ))).const_mul (2*(1+1/δ))
    have h₂ := (h₁.const_add (1+δ)).const_mul ((1+δ)^2)
    have h₃ := h₂.add (hAP.const_mul (4*(1+1/δ)))
    simpa only [V, mul_zero, add_zero, pow_succ _ 2] using h₃
  have hevent :
      ∀ᶠ b in atTop, 2 ≤ logarithm b ∧ Q b ≤ 1/2 ∧ 0 < P b ∧ U b ≤ 1+δ ∧ V b ≤ 1+ε := by
    filter_upwards [logarithm_tendsto.eventually (eventually_ge_atTop 2),
      hQ.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hP.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
      hU.eventually (ge_mem_nhds (by linarith : (1:ℝ)<1+δ)),
      hV.eventually (ge_mem_nhds hδε)] with b hL hQ hP hU hV
    exact ⟨hL,hQ,hP,hU,hV⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp hevent
  refine ⟨B, fun b hb l q hl hll hq hqu hEq hlo => ?_⟩
  obtain ⟨hL,hQs,hPs,hUs,hVs⟩ := hB b hb
  have hLp : 0 < logarithm b := by linarith
  rw [show Real.log ((b:ℝ)+1) = logarithm b by simp [logarithm,degree]] at hlo ⊢
  obtain ⟨hQ',hpq,ha⟩ := branch_probability_bounds b hL hQs hl hll hq hqu hEq hlo
  have hPl : P b * logarithm b ≤ degree b*q := by
    refine le_trans (le_of_eq ?_) hpq
    unfold P Q
    field_simp [hLp.ne', (degree_pos b).ne']
    ring
  let r := BranchCube.reciprocal b q 0
  have hr : 0 ≤ r := (BranchCube.reciprocal_pos hq.le hqu.le b 0)
  have hrec := BranchCube.reciprocal_sharp (b:=b) hq hqu.le
  unfold BranchCube.inverseBound at hrec
  rw [show (b:ℝ)+1=degree b by simp [degree]] at hrec
  have hrU : r * logarithm b ≤ U b := by
    have hpL : 0 < P b * logarithm b := mul_pos hPs hLp
    have hinv := one_div_le_one_div_of_le hpL hPl
    have hsq := one_div_le_one_div_of_le (sq_pos_of_pos hpL)
      (pow_le_pow_left₀ hpL.le hPl 2)
    have hrec' : r ≤ 1/(P b * logarithm b) + 3/(P b * logarithm b)^2 :=
      hrec.trans (add_le_add hinv (by simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤3)))
    refine (mul_le_mul_of_nonneg_right hrec' hLp.le).trans_eq ?_
    unfold U
    field_simp [hPs.ne',hLp.ne']
    ring
  have hrR : r ≤ R b := (le_div_iff₀ hLp).mpr (hrU.trans hUs)
  have hC' : traceStep r q ((1-q)^b) l 1 4 ≤ C b :=
    traceStep_mono hr hrR hq.le hQ' ha hl.le hll zero_lt_one (by norm_num) le_rfl
  have hnonneg : 0 ≤ traceStep r q ((1-q)^b) l 1 4 := by
    have hapos : 0 ≤ (1-q)^b := pow_nonneg (sub_nonneg.mpr hqu.le) _
    unfold traceStep
    positivity
  have hBound := traceStep_mono hr hrR hq.le hQ' ha hl.le hll hδ hnonneg hC'
  refine ⟨δ,hδ,(le_div_iff₀ hLp).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_right hBound hLp.le).trans ((le_of_eq ?_).trans hVs)
  unfold traceStep V R
  rw [show logarithm b / degree b = Q b by rfl,show 2 * logarithm b ^ 3 / degree b = A b by rfl]
  field_simp [hLp.ne',hδ.ne']
  ring

end
end Transition.BranchHeap


#print axioms Transition.BranchHeap.trace_asymptotic

