import Transition.Anchors
import Transition.BranchFirstMomentUnique
import Transition.FirstMomentExpectation
import Transition.GeometryVacancyScale
import Transition.RelaxedAnchorSurvive

namespace Transition.Relaxed

noncomputable section
open Classical Real Filter Finset P8Hardcore

variable {d : ℕ} {p q r : ℝ}

theorem firstMomentRate_strictly_decreases_after_root
    (hp : 0 < p) (hroot : firstMomentRate d p = 0)
    (hpq : p ≤ q) (hqr : q < r) (hr : r ≤ 1/2) :
    firstMomentRate d r < firstMomentRate d q := by
  have hzero : firstMomentRate d 0 = 0 := by simp [firstMomentRate,edgeCost]
  obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_zero hp (firstMomentRate_continuous d).continuousOn
    (hzero.trans hroot.symm)
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope (firstMomentRate d) hqr
    (firstMomentRate_continuous d).continuousOn (by
      intro z hz
      have h₀ : 0 < z := hp.trans_le hpq |>.trans hz.1
      have h₁ : z < 1/2 := hz.2.trans_le hr
      have h₂ : 0 < 1-z := by linarith
      have hlog := (Real.hasDerivAt_mul_log h₂.ne').comp z ((hasDerivAt_id' z).const_sub 1)
      have hd := ((Real.hasDerivAt_mul_log h₀.ne').neg.sub hlog).add
        ((edgeCost_deriv h₁).const_mul (d:ℝ))
      convert hd.differentiableAt.differentiableWithinAt using 1
      ext z'
      simp [firstMomentRate, Function.comp_apply])
  have hdecay := firstMomentRate_deriv_anti d hx.1 ((hx.2.trans_le hpq).trans hz.1) (hz.2.trans_le hr)
  rw [hx',hz'] at hdecay
  have h := (div_lt_iff₀ (sub_pos.mpr hqr)).mp hdecay
  linarith

private theorem one_le_anchorCount {n m : ℕ} {u : Pairing n d} {S : Finset (Fin n)}
    (hS : S ∈ powersetCard m univ) (hu : noInternalPairs S u) : 1 ≤ anchorCount m u := by
  have h := single_le_sum (f := fun S => if noInternalPairs S u then (1:ℝ) else 0)
    (fun S _ => by
      change 0 ≤ (if noInternalPairs S u then (1:ℝ) else 0)
      split <;> norm_num) hS
  simpa only [if_pos hu, anchorCount] using h

theorem anchor_probability_le_mean {n m : ℕ} :
    uniformFunctionPairingProb n d (fun p => 0 < anchorCount m p) ≤ anchorMean n d m := by
  rw [pairingProb_as_mean, anchorMean]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (Nat.cast_nonneg _)
  change (if 0 < anchorCount m p then 1 else 0) ≤ anchorCount m p
  split_ifs with h
  · have hh : ∃ S ∈ powersetCard m (univ : Finset (Fin n)), noInternalPairs S p := by
      by_contra! hno
      have hzero : anchorCount m p = 0 := by
        unfold anchorCount
        exact sum_eq_zero fun S hS => if_neg (hno S hS)
      exact h.ne' hzero
    obtain ⟨S,hS,hp⟩ := hh
    exact one_le_anchorCount hS hp
  · unfold anchorCount
    exact sum_nonneg fun S _ => by split <;> norm_num

/-- At any fixed density strictly above the genuine positive first-moment
root, the independent-set count vanishes with high probability. -/
theorem maximumSize_whp_lt_of_firstMomentRoot (hd : 0 < d)
    (hp : 0 < p) (hroot : firstMomentRate d p = 0) (hpq : p < q) (hq : q < 1/2) :
    WithHighProbabilityDegree d fun n G => (maximumSize G:ℝ)/n < q := by
  let k := fun n : ℕ => ⌈q*(n:ℝ)⌉₊
  have hac : firstMomentRate d q < 0 := by
    simpa only [hroot] using firstMomentRate_strictly_decreases_after_root hp hroot le_rfl hpq hq.le
  let c := -firstMomentRate d q
  have hc : 0 < c := neg_pos.mpr hac
  have hq' := hp.trans hpq
  have hhalf : ∀ᶠ n : ℕ in atTop, 2*k n < n := by
    have h := show 0 < 1-2*q by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2/(1-2*q)))] with n hn
    have hh := (div_le_iff₀ h).mp hn
    exact_mod_cast (show 2*(k n:ℝ) < n by
      linarith only [hh,Nat.ceil_lt_add_one (mul_nonneg hq'.le (Nat.cast_nonneg n))])
  apply function_pairing_whp d _ (fun n p => 0 < anchorCount (k n) p)
  · intro n u h
    by_cases hn : 0 < n
    · have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      have hk : k n ≤ maximumSize (graphOfPairing u).val := by
        exact (Nat.ceil_le).mpr ((le_div_iff₀ hN).mp (not_lt.mp h))
      obtain ⟨S,hS⟩ := independent_subset _ hk
      have hmem : S.val ∈ powersetCard (k n) univ := mem_powersetCard.mpr ⟨subset_univ _,hS⟩
      have hyes := (noInternalPairs_graph u S.val).mpr S.property
      exact zero_lt_one.trans_le (one_le_anchorCount hmem hyes)
    · have h0 : n = 0 := by omega
      exact (h (by simp [h0,hq'])).elim
  · intro ε hε
    filter_upwards [hhalf,Vacancy.degree_decay d 4 hc (show 0 < ε/exp 4 by positivity)]
      with n hhalf' hdecay he
    have hn : 0 < n := by omega
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    let m := k n
    let r := (m:ℝ)/n
    have hrq : q ≤ r := (le_div_iff₀ hn').mpr (Nat.le_ceil _)
    have hru : r < 1/2 := by
      unfold r
      rw [div_lt_iff₀ hn']
      have h := Nat.cast_lt (α := ℝ).mpr hhalf'
      push_cast at h
      linarith
    have hr : firstMomentRate d r ≤ -c := by
      rcases lt_or_eq_of_le hrq with hrq|hrq
      · exact (firstMomentRate_strictly_decreases_after_root hp hroot hpq.le hrq hru.le).le.trans_eq (by simp [c])
      · simp [← hrq,c]
    refine anchor_probability_le_mean.trans ?_
    have hlog := (abs_le.mp (firstMoment_log_error hn hd he hhalf')).2
    have hmean := anchor_mean_pos he hhalf'.le
    rw [← Real.exp_log hmean]
    calc
      exp (Real.log (anchorMean n d m)) ≤ exp (4+4*Real.log ((n:ℝ)*d)-c*n) := by
        apply exp_le_exp.mpr
        linarith only [hlog,mul_le_mul_of_nonneg_left hr hn'.le]
      _ = exp 4 * (((n:ℝ)*d)^4*exp (-c*n)) := by
        rw [show 4+4*Real.log ((n:ℝ)*d)-c*n =
            4+((4:ℕ):ℝ)*Real.log ((n:ℝ)*d)+ -c*n by norm_num; ring,
          exp_add _ (-c*n), exp_add 4 _, exp_nat_mul, exp_log (by positivity), mul_assoc]
      _ ≤ exp 4 * ((((n:ℝ)*d+1)^4)*exp (-c*n)) := by
        gcongr
        linarith
      _ ≤ ε := by
        rw [mul_comm]
        exact (le_div_iff₀ (exp_pos 4)).mp hdecay

end
end Transition.Relaxed

#print axioms Transition.Relaxed.maximumSize_whp_lt_of_firstMomentRoot
