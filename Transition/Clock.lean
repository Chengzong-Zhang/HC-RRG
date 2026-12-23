import Transition.RootSpec

namespace Transition
open P8Hardcore Real Filter
noncomputable section
open Classical

variable {n : ℕ}
section
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
theorem clock {z : ℝ} (hz : 0 < z) (f : State G → ℝ) (X : State G) :
    negativeGenerator G (fun _ => z) f X =
      (Fintype.card V:ℝ) * (1+z) * (f X - step (heatBath G z) f X) := by
  rw [heatBath_step_eq G z hz, negativeGenerator, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  field_simp
  ring

theorem thermal {z : ℝ} (hz : 0 < z) :
    IsProbability (hardCore G (fun _ => z)) ∧ IsKernel (heatBath G z) ∧
    IsReversible (hardCore G (fun _ => z)) (heatBath G z) ∧
    evolve (heatBath G z) (hardCore G (fun _ => z)) = hardCore G (fun _ => z) := by
  refine ⟨⟨fun X => (hardCore_pos G _ (fun _ => hz) X).le, hardCore_sum G _ (fun _ => hz.le)⟩,
    ⟨heatBath_nonneg G z hz, heatBath_sum G z hz⟩, heatBath_balance G z hz, ?_⟩
  funext Y
  unfold evolve
  conv_lhs => arg 2; ext x; rw [heatBath_balance G z hz x Y]
  rw [← Finset.mul_sum, heatBath_sum G z hz, mul_one]

end
theorem rate_pos {z : ℝ} (hz : 1 < z) : 0 < I z := by
  have hz' : 0 < z := by linarith
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity : 0 < 4*z)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hz)]

theorem prob_mono {d : ℕ} {A B : Graph n → Prop} (h : ∀ H, A H → B H) :
    uniformProb d n A ≤ uniformProb d n B := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro H hH
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h H.val (Finset.mem_filter.mp hH).2⟩

theorem fast_of_window (hw : Theorem12)
    (hpos : ∀ᶠ d : ℕ in atTop, ∀ s b₁, Scale d s → Turn d s b₁ → power d (-0.24) ≤ b₁) :
    ExactFast := by
  filter_upwards [hw.1, hw.2, hpos] with d ht hf hp
  obtain ⟨s,hs,_⟩ := ht.1
  obtain ⟨b,hb,_⟩ := ht.2 s hs
  obtain ⟨a,A,ha,hA,hh⟩ := hf
  refine ⟨a,A,ha,hA,fun η hη => ?_⟩
  obtain ⟨m,hm⟩ := hh η hη
  refine ⟨m,fun n hn he hd => (hm n hn he hd).trans (prob_mono fun H h z hz h1 => ?_)⟩
  have hl := Real.log_nonpos hz.le h1
  have hx := hp s b hs hb
  simpa only [Real.exp_log hz] using
    (h s b hs hb (Real.log z) (by linarith)).1

set_option maxHeartbeats 1800000 in
/-- P8: common time and coefficient for the full interval at each fixed d. -/
theorem p8_of_fast (fast : ExactFast) : P8Positive := by
  intro δ hδ
  obtain ⟨m,hm⟩ := eventually_atTop.1 fast
  refine ⟨m+1, by omega, fun d hd => ?_⟩
  obtain ⟨a,A,_,hA,hh⟩ := hm d (by omega)
  refine ⟨4*A,by positivity,fun η hη => ?_⟩
  obtain ⟨k,hk⟩ := hh η hη
  refine ⟨k,fun n hn he hdn =>
    (hk n hn (he.mul_right d) hdn).trans (prob_mono fun H h z hz hu => ?_)⟩
  have hz1 : z ≤ 1 := hu.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ d by omega)) (by linarith))
  obtain ⟨t,ht,_,hle⟩ := h z hz hz1 (1/4) (by norm_num) (by norm_num)
  refine ⟨t,hle.trans ?_,ht.1⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(1/4) by positivity)
  calc
    _ ≤ A*n*(4*n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end
end Transition
