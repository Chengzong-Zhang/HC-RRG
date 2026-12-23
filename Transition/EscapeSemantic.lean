import Transition.EscapeRoot
import Transition.EscapeSpec
import Transition.RelaxedKernel
import Transition.Literal

namespace Transition.EscapeMarks
open Classical Finset Filter Real P8Hardcore
noncomputable section
variable {n d : ℕ} {G : Graph n}

theorem birthTarget_eq (X : Config G) (i : Fin n) :
    birthTarget G X i = (Relaxed.put G X i true).val := by
  ext j
  by_cases h : j = i
  · subst j
    rw [Relaxed.put_here]
    unfold birthTarget
    split <;> simp_all
  · rw [Relaxed.put_away G X i true h]
    unfold birthTarget
    split <;> simp [h]

theorem escapeKernel_eq (hn : 0 < n) {z : ℝ} (hz : 0 < z) :
    escapeKernel G z = heatBath G z := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [← Relaxed.bath_eq_heatBath G hz]
  funext X Y
  have hr (i : Fin n) : (Relaxed.put G X i false).val = X.val.erase i := by
    ext j
    by_cases h : j = i
    · subst j
      simp [Relaxed.put_here]
    · rw [Relaxed.put_away G X i false h]
      simp [h]
  simp only [Relaxed.bath,Relaxed.scan,Fintype.card_fin,if_neg hn.ne',
    escapeKernel,pointMass,Subtype.ext_iff,birthTarget_eq,hr]
 
set_option maxHeartbeats 1500000 in
theorem escapeMass_eq (z : ℝ) : escapeMass G z = law G z := by
  refine Eq.trans ?_ (literal_law G z)
  exact congrArg (fun S : Fintype (State G) => fun X : State G =>
    z^X.val.card / ∑ Y ∈ @Finset.univ (State G) S, z^Y.val.card) (Small.stateFintype_eq G)

theorem survival_eq (hn : 0 < n) {z : ℝ} (hz : 0 < z) (S : State G) (t : ℕ) :
    survival G d z S.val t = stay G d z S t := by
  induction t with
  | zero =>
    funext X
    rw [survival,stay]
    rfl
  | succ t ih =>
    funext X
    rw [survival,stay,ih,escapeKernel_eq hn hz]
    rfl

theorem escape_semantic_of (h : Escape) : EscapeSemantic := by
  apply eventually_atTop.mp
  filter_upwards [h.1,h.2,eventually_ge_atTop 1] with d ht hg hd
  obtain ⟨γ,hγ,hg⟩ := hg
  refine ⟨ht.1,ht.2,γ,hγ,fun q hq => ?_⟩
  obtain ⟨C,hC,hp⟩ := hg q hq
  refine ⟨C,hC,fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := hp (min ε (1/2)) (by positivity)
  refine ⟨m,fun n hn heven hdn => ?_⟩
  have hr := hm n hn heven hdn
  unfold uniformProb at hr
  constructor
  · change 0 < Fintype.card (RegularGraph d n)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hr
    linarith [min_le_right ε (1/2)]
  · refine ((sub_le_sub_left (min_le_left ε (1/2)) 1).trans hr).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine card_le_card (fun G hG => ?_)
    simp only [mem_filter] at hG ⊢
    refine ⟨mem_univ _,?_⟩
    intro s b hs hb z hz hzu S hS hcard
    have hz' : 0 < z :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _).trans_le hz
    have hpos : 0 < n := by omega
    have hroot := hG.2 s b hs hb z hz hzu (⟨S,hS⟩ : State G.val) hcard
    constructor
    · intro f hf
      simp only [escapeKernel_eq hpos hz',escapeMass_eq]
      exact hroot.1 f hf
    · intro X
      rw [show S = (⟨S,hS⟩ : State G.val).val from rfl,survival_eq hpos hz']
      exact hroot.2 X

theorem escape_semantic_proved : EscapeSemantic :=
  escape_semantic_of escape_proved

end
end Transition.EscapeMarks

#print axioms Transition.EscapeMarks.escape_semantic_proved
