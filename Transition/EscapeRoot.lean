import Transition.RelaxedFineMesh
import Transition.EscapeFinite
import Transition.ExitEscape
import Transition.Threshold

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter P8Hardcore
variable {n d : ℕ}

theorem independent_slack (r : SharpDegree d) : zeta d/(2*L d) ≤ eps d := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast r.hd
  have hl : 1 ≤ L d := by linarith [r.hL]
  have hh : 0 ≤ zeta d := by unfold zeta; positivity
  refine (div_le_self hh (by linarith : 1 ≤ 2*L d)).trans ?_
  rw [eps,← neg_pow r.hd]
  unfold zeta
  exact (Real.rpow_le_rpow_of_nonpos (by linarith : (0:ℝ)<d)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hl) (by norm_num : (-0.5:ℝ) ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hd (by norm_num))

theorem escape_energy_proved : ExitPath.EscapeEnergy := by
  refine ⟨thresholds_proved,?_⟩
  filter_upwards [sharp_degree,escape_marks_simultaneous,Relaxed.independence_upper_proved]
    with d r hmarks hind
  refine ⟨gamma d,gamma_pos r.hd,fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := (Relaxed.whp_and hmarks hind) ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp (precise_eventual r.hd)
  refine ⟨max m k,fun n hn he hdn => (hm n (by omega) he hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro H hH
  simp only [mem_filter] at hH ⊢
  have hG := hH.2
  refine ⟨mem_univ _,?_⟩
  intro s β hs ht w hw hu S hS f hf
  have hn' := r.hd.trans hdn
  haveI : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨hr,hsize⟩ := hG.1.2 s hs
  have hsharp : (S.val.card:ℝ) ≤ (s+eps d)*N n d :=
    (hG.2 s hs S).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (independent_slack r)) (by unfold N; positivity))
  have a : EscapeData H.val S.val d w s β :=
    ⟨r,hn',hk n (by omega),fun i => (H.property i).le,hs,ht,hw,hu,hG.1.1,hr,
      S.property,hS,hsize S,hsharp⟩
  apply a.energy f
  intro X hx
  have hh : inRegion H.val d S X := Classical.byContradiction fun h => hx (hf X h)
  unfold inRegion at hh
  exact hh.trans_eq (by ring)

theorem escape_proved : Transition.Escape :=
  ExitPath.escape_iff_energy.mpr escape_energy_proved

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.escape_energy_proved
#print axioms Transition.EscapeMarks.escape_proved
