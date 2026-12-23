import Transition.FineIteration
import Transition.CoarseExposure
import Transition.RelaxedFiberTransfer

/-! The exact geometric lower bound in the proof of Theorem 4.1. -/
namespace Transition
noncomputable section
open Real Filter

private theorem exp_neg_two_le_one_sub {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1/2) :
    exp (-2*x) ≤ 1-x := by
  rw [show -2*x = -(2*x) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith

theorem coarse_failure_le_geometric {d : ℕ} (hd : 0 < d)
    {η : ℝ} (hη : 0 < η) (hsmall : 8*η ≤ 1/2)
    (hbudget : (16*0.09)*η < power d (-0.15)) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ 0.09*N n d →
      exp (-N n d * power d (-0.15)) ≤ η*(1-8*η)^j := by
  let cost := power d (-0.15) - (16*0.09)*η
  have hcost : 0 < cost := sub_pos.mpr hbudget
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  filter_upwards [eventually_ge_atTop ⌈(-log η/cost)*(d:ℝ)⌉₊] with n hn
  intro j hj
  have hn' : (-log η/cost)*(d:ℝ) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn'' : -log η ≤ N n d*cost := by
    rw [N, ← div_le_iff₀ hcost]
    exact (le_div_iff₀ hd').mpr hn'
  have hpow : exp (-16*η*(j:ℝ)) ≤ (1-8*η)^j := by
    rw [mul_comm (-16*η) (j:ℝ), exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [show -16*η = -2*(8*η) by ring]
    exact exp_neg_two_le_one_sub (by positivity) hsmall
  calc
    exp (-N n d * power d (-0.15)) ≤ exp (log η + -16*η*(j:ℝ)) := by
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hj (show 0 ≤ 16*η by positivity)
      dsimp [cost] at hn''
      linarith
    _ = η * exp (-16*η*(j:ℝ)) := by rw [exp_add,exp_log hη]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hη.le

theorem coarse_geometric_iteration (u : ℕ → ℝ) (j : ℕ) {η err prefactor : ℝ}
    (hη : 0 ≤ η) (hsmall : 8*η ≤ 1/2)
    (hfactor : 1-6*η ≤ prefactor) (hfailure : err ≤ η*(1-8*η)^j)
    (hzero : u 0 = 1) (hstep : ∀ i < j, prefactor*(u i - err) ≤ u (i+1)) :
    ∀ i ≤ j, (1-8*η)^i ≤ u i := by
  have hbase : 0 ≤ 1-8*η := by linarith
  have hbase' : 1-8*η ≤ 1 := by linarith
  have hprefactor : 0 ≤ 1-6*η := by linarith
  intro i
  induction i with
  | zero => intro _; simp [hzero]
  | succ i ih =>
    intro hi
    have hij : i < j := by omega
    have hprevious := ih hij.le
    have hfailure' : err ≤ η*(1-8*η)^i :=
      hfailure.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hbase hbase' hij.le) hη)
    have hpow : 0 ≤ (1-8*η)^i := pow_nonneg hbase i
    have hsurvive : (1-η)*(1-8*η)^i ≤ u i - err := by linarith
    have hsurvive' : 0 ≤ u i - err :=
      (mul_nonneg (by linarith) hpow).trans hsurvive
    rw [pow_succ]
    calc
      (1-8*η)^i*(1-8*η) ≤ (1-6*η)*((1-η)*(1-8*η)^i) := by
        rw [← mul_assoc, mul_comm ((1-8*η)^i) (1-8*η)]
        apply mul_le_mul_of_nonneg_right _ hpow
        nlinarith [sq_nonneg η]
      _ ≤ (1-6*η)*(u i - err) := mul_le_mul_of_nonneg_left hsurvive hprefactor
      _ ≤ prefactor*(u i - err) := mul_le_mul_of_nonneg_right hfactor hsurvive'
      _ ≤ u (i+1) := hstep i hij

theorem coarse_paper_iteration {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (S : Finset V) (σ : Bool) (j : ℕ) (a : ℝ)
    {D η decay : ℝ} (hd : 0 < D) (hη : 0 ≤ η) (hsmall : 8*η ≤ 1/2)
    (hs : (S.card:ℝ)/(8*D^2) ≤ η)
    (hfailure : exp (-D*decay) ≤ η*(1-8*η)^j)
    (hbad : ∀ i < j, badMass G S σ i D η (a+((i:ℝ)+1)/D) ≤
      exp (-D*decay)*refMass S σ i D a) :
    ∀ i ≤ j, (1-8*η)^i ≤ H G S σ i (exp (a+i/D)) / refMass S σ i D a := by
  let u := fun i : ℕ => H G S σ i (exp (a+i/D)) / refMass S σ i D a
  have h5 : 0 ≤ 1-5*η := by linarith
  apply coarse_geometric_iteration u j hη hsmall (step_factor S σ h5 hd hs) hfailure
  · simp [u, layer_zero G S σ a D, (ref_pos S σ 0 D a).ne']
  · intro i hi
    simpa only [u, Nat.cast_succ] using normalized_step G S σ i hd h5 a (hbad i hi)

end
end Transition

namespace Transition.Relaxed
noncomputable section
open Real Filter P8Hardcore

/-- §4, lines 914–916, on the same uniform simple graph event as the
coarse lower mesh. The exponent is the current layer i, including i=0. -/
def CoarseGeometricMesh : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
    ∀ s, Scale d s → ∀ (σ : Bool) (S : State G), S.val.card = coarseSize n d s →
    ∀ b ∈ mesh d (log 1.05), ∀ j : ℕ, (j:ℝ) ≤ 0.09*N n d →
      ∀ i ≤ j, (1-8*power d (-0.302))^i ≤
        H G S.val σ i (exp (b-j/N n d+i/N n d)) /
          refMass S.val σ i (N n d) (b-j/N n d)

theorem coarse_geometric_mesh_proved : CoarseGeometricMesh := by
  filter_upwards [large_degree, coarse_lower_of_fibers coarse_fibers_proved,
    (neg_power_limit (by norm_num : (0:ℝ)<0.302)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    (neg_power_limit (by norm_num : (0:ℝ)<0.152)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with d hd hmesh hη hratio
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have hpos : 0 < power d (-0.302) := by unfold power; positivity
  have hsmall : 8*power d (-0.302) ≤ 1/2 := by linarith
  have hsplit : power d (-0.152)*power d (-0.15) = power d (-0.302) := by
    unfold power
    rw [← Real.rpow_add hd']
    norm_num
  have hmargin : (16*0.09)*power d (-0.302) < power d (-0.15) := by
    have hdecay : 0 < power d (-0.15) := by unfold power; positivity
    calc
      (16*0.09)*power d (-0.302) = ((16*0.09)*power d (-0.152))*power d (-0.15) := by
        rw [← hsplit]
        ring
      _ < 1 * power d (-0.15) := mul_lt_mul_of_pos_right (by linarith) hdecay
      _ = _ := one_mul _
  refine whp_upgrade hmesh ?_
  filter_upwards [ready_eventually hd.1 hpos hpos,
    coarse_failure_le_geometric hd.1 hpos hsmall hmargin] with n hn hfailure G hg
  intro s hs σ S hS b hb j hj
  letI : NeZero n := ⟨hn.1.ne'⟩
  have hN : 0 < N n d := by have := hn.1; unfold N; positivity
  have hj' := hj.trans (mul_le_of_le_one_left hN.le (by norm_num : (0.09:ℝ) ≤ 1))
  have hcard : (S.val.card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ S.val).trans_eq (Fintype.card_fin n)
  have hs' : (S.val.card:ℝ)/(8*(N n d)^2) ≤ power d (-0.302) :=
    (div_le_div_of_nonneg_right hcard (by positivity)).trans (small_errors hd.1 hn hj').2.2.2.2
  exact coarse_paper_iteration G S.val σ j (b-j/N n d) hN hpos.le hsmall hs'
    (hfailure j hj) (by simpa only [neg_mul] using hg s hs σ S hS b hb j hj)

end
end Transition.Relaxed

#print axioms Transition.coarse_failure_le_geometric
#print axioms Transition.coarse_paper_iteration
#print axioms Transition.Relaxed.coarse_geometric_mesh_proved
