import Transition.RelaxedMeshParts
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {n d j : ℕ} {s δ ε E b β : ℝ} {G : Graph n} {σ : Bool}

theorem W_upper_mesh_radius (hn : 0 < n) (hd : 0 < d) (hs : 0 ≤ s) {J : ℝ}
    (he : 1 ≤ N n d*ε) (hδ : 0 ≤ δ) (hu : δ ≤ ε)
    (S : State G) (hm : S.val.card = ⌊(s-δ)*N n d⌋₊)
    (hj : (j:ℝ) ≤ J * N n d)
    (h : H G S.val σ j (exp b) ≤ exp (N n d*E)*refMass S.val σ j (N n d) (b-j/N n d)) :
    W G S σ j (exp b) ≤ exp (N n d*(layerProfile d s (if σ then 1 else 0) (j/N n d) b
      + E + 2*ε*J)) := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hp : 0 < N n d := by unfold N; positivity
  have hr := ref_pos S.val σ j (N n d) (b-j/N n d)
  rw [W_eq G S σ j (by positivity : 0 < 1+exp b)]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) ?_
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hr.ne',
    Real.log_pow,Real.log_exp,Real.log_exp,Real.log_pow]
  have hg := log_reference (j:=j) hn hd S.val σ b s
  have hw := soft_lip (b-j/N n d) b
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/N n d)] at hw
  have ht := mul_le_mul (anchor_round hp he hs hm hδ hu).2
    (hw.trans ((div_le_iff₀ hp).mpr hj)) (abs_nonneg _)
    (show 0 ≤ 2*N n d*ε from le_trans zero_le_one (by linarith only [he]))
  rw [← abs_mul,abs_le] at ht
  unfold soft at ht hg
  linarith [(factorial_cost j).1]

theorem W_upper_mesh (hn : 0 < n) (hd : 0 < d) (hs : 0 ≤ s)
    (he : 1 ≤ N n d*ε) (hδ : 0 ≤ δ) (hu : δ ≤ ε)
    (S : State G) (hm : S.val.card = ⌊(s-δ)*N n d⌋₊)
    (hj : (j:ℝ) ≤ N n d)
    (h : H G S.val σ j (exp b) ≤ exp (N n d*E)*refMass S.val σ j (N n d) (b-j/N n d)) :
    W G S σ j (exp b) ≤ exp (N n d*(layerProfile d s (if σ then 1 else 0) (j/N n d) b
      + E + 2*ε)) := by
  simpa only [one_mul, mul_one] using
    W_upper_mesh_radius (J := 1) hn hd hs he hδ hu S hm (by simpa only [one_mul]) h

theorem W_upper_radius (hn : 0 < n) (hd : 0 < d) (hs : 0 ≤ s)
    (he : 1 ≤ N n d*ε) (hδ : 0 ≤ δ) (hu : δ ≤ ε) {J κ : ℝ}
    (hint : (2*J+2*s)*(1/d) ≤ κ)
    (h : UpperLayers G σ d s δ β E)
    (S : State G) (hm : S.val.card = ⌊(s-δ)*N n d⌋₊)
    (hb : 0 ≤ b) (hβ : b ≤ β) (hj : (j:ℝ) ≤ J*N n d) (hjn : j ≤ n) :
    W G S σ j (exp b) ≤ exp (N n d*(layerProfile d s (if σ then 1 else 0) (j/N n d) b
      + E + 2*ε*J + κ)) := by
  have hp : 0 < N n d := by unfold N; positivity
  obtain ⟨x,hx,hb'⟩ := mesh_cover hd hb hβ
  have hw := W_upper_mesh_radius hn hd hs he hδ hu S hm hj (h S hm x hx j hjn)
  refine (W_move G S σ j b x).trans ((mul_le_mul_of_nonneg_left hw (exp_nonneg _)).trans ?_)
  rw [← exp_add,exp_le_exp]
  have h1 := profile_lip d hs (by positivity : 0 ≤ (j:ℝ)/N n d) (if σ then 1 else 0) x b
  rw [abs_sub_comm x b] at h1
  have h2 : (j:ℝ)/N n d+s ≤ J+s := add_le_add_right ((div_le_iff₀ hp).mpr hj) s
  have hJ : 0 ≤ J := (div_nonneg (Nat.cast_nonneg j) hp.le).trans ((div_le_iff₀ hp).mpr hj)
  have h3 := (le_abs_self _).trans (h1.trans (mul_le_mul h2 hb' (abs_nonneg _) (by positivity)))
  have h4 := mul_le_mul (add_le_add hj (anchor_round hp he hs hm hδ hu).1) hb' (abs_nonneg _)
    (by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 hp.le,mul_le_mul_of_nonneg_left hint hp.le]

theorem W_upper (hn : 0 < n) (hd : 0 < d) (hs : 0 ≤ s)
    (he : 1 ≤ N n d*ε) (hδ : 0 ≤ δ) (hu : δ ≤ ε)
    (hint : (2+2*s)*(1/d) ≤ ε)
    (h : UpperLayers G σ d s δ β E)
    (S : State G) (hm : S.val.card = ⌊(s-δ)*N n d⌋₊)
    (hb : 0 ≤ b) (hβ : b ≤ β) (hj : (j:ℝ) ≤ N n d) :
    W G S σ j (exp b) ≤ exp (N n d*(layerProfile d s (if σ then 1 else 0) (j/N n d) b
      + E + 3*ε)) := by
  have hjn : j ≤ n := Nat.cast_le (α:=ℝ) |>.mp
    (hj.trans (div_le_self (by positivity) (by exact_mod_cast hd)))
  have hw := W_upper_radius (J := 1) hn hd hs he hδ hu (by simpa only [mul_one] using hint)
    h S hm hb hβ (by simpa only [one_mul]) hjn
  refine hw.trans (le_of_eq (congrArg exp ?_))
  ring
end
end Transition.Relaxed
