import Transition.RelaxedUnion
import Transition.RelaxedNet
import Transition.RelaxedReady
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical

variable {n d : ℕ} {β a : ℝ}

theorem grid_decay (d : ℕ) (β : ℝ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (mesh d β).card * (((n:ℝ)+1) *
      (((n:ℝ)+1) * (((n:ℝ)*d+1)^4 * exp (-a*n)))) ≤ ε := by
  let C := ((mesh d β).card:ℝ)*4*((d:ℝ)+1)^4
  have h : Tendsto (fun n : ℕ => C*((n:ℝ)^6 * exp (-a*n))) atTop (nhds 0) := by
    have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 a ha).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,show (6:ℝ) = (6:ℕ) by norm_num,Real.rpow_natCast,mul_zero]
      using (tendsto_const_nhds (x:=C)).mul hx
  filter_upwards [h.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)] with n hh hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ)+1 ≤ 2*n := by linarith
  have h2 : (n:ℝ)*d + 1 ≤ (d+1:ℝ)*n := by linarith
  refine le_trans ?_ hh.le
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 4)
    (exp_nonneg (-a*n))
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h1 (mul_le_mul h1 h3 (by positivity) (by positivity)) (by positivity)
      (by positivity)) (Nat.cast_nonneg (mesh d β).card)) ?_
  exact le_of_eq (by unfold C; ring)

theorem mesh_whp (hd : 0 < d) (ha : 0 < a)
    (β : ℝ) (P : ∀ n, Graph n → Prop)
    (test : ∀ n, ℝ → ℕ → ℕ → Transition.Pairing n d → Prop)
    (witness : ∀ (n : ℕ) (p : SimpleFunctionPairing n d), ¬P n (graphOfPairing p).val →
      ∃ b ∈ mesh d β, ∃ j ∈ range (n+1), ∃ i ∈ range (n+1), test n b j i p.val)
    (prob : ∀ᶠ n : ℕ in atTop, Even (n*d) → ∀ b ∈ mesh d β, ∀ j ∈ range (n+1),
      ∀ i ∈ range (n+1), uniformFunctionPairingProb n d (test n b j i) ≤
      ((n:ℝ)*d+1)^4 * exp (-(N n d*a))) :
    WithHighProbabilityDegree d P := by
  apply function_pairing_whp d P (fun n p => ∃ b ∈ mesh d β, ∃ j ∈ range (n+1),
    ∃ i ∈ range (n+1), test n b j i p) witness
  intro ε hε
  filter_upwards [prob,grid_decay d β (show 0 < a/d by positivity) hε] with n hp hh he
  let q := ((n:ℝ)*d+1)^4 * exp (-(N n d*a))
  let I := range (n+1)
  have h := union_prob (mesh d β)
    (fun b p => ∃ j ∈ I, ∃ i ∈ I, test n b j i p) (q:=I.card*(I.card*q))
    (fun b hb => union_prob I (fun j p => ∃ i ∈ I, test n b j i p)
      (fun j hj => union_prob I (test n b j) (hp he b hb j hj)))
  simp only [I,card_range,Nat.cast_add,Nat.cast_one,q,
    show -(N n d*a) = -(a/(d:ℝ))*n by unfold N; ring] at h
  exact h.trans hh
end
end Transition.Relaxed
