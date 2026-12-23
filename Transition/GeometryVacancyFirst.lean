import Transition.GeometryVacancyRelative
import Transition.GeometryVacancyControl

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {C : Type} [Fintype C]

theorem untrimmed (w : C → ℝ) (Y : C → Prop)
    (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514) :
    scored (d:=d) w Y 1 =
      fun x => if hits Y x then vacancy (fun c => 1-w c) x else 0 := by
  funext x
  have h : vacancy (fun c => 1-w c) x ≤ 1 := by
    apply prod_le_one
    · intro i _
      dsimp only
      linarith [(hw (x i)).2]
    · intro i _
      exact sub_le_self _ (hw _).1
  simp only [scored,min_eq_left h]

def relativeControl (d : ℕ) (H : Finset (Fin n)) (f : Fin n → C)
    (blank : C) (w : C → ℝ) (Y : C → Prop) (b : ℝ) (G : Graph n) :=
  b ≤ reference G d H f blank w Y →
  |observedProduct G H f w Y 1 - Fintype.card (Outside H)*reference G d H f blank w Y| ≤
    Fintype.card (Outside H)*(reference G d H f blank w Y/10)

theorem graph_relative_control [NeZero d]
    (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (Y : C → Prop) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514)
    {b : ℝ} (hb : 0 < b) :
    simpleAndFailureProbability d n (relativeControl d H f blank w Y b) ≤
      ((Fintype.card (Outside H × Fin d):ℝ)+1)^Fintype.card C *
        (2*exp (-(Fintype.card (Outside H):ℝ)*b/440)) := by
  let e := splitSlots H d
  let a := vertexColor H d f
  let U := scored (d:=d) w Y 1
  let test := fun p => b ≤ conditionalMean (slotLaw e a blank p) U ∧
      blockDeviation (slotLaw e a blank p) U (conditionalMean (slotLaw e a blank p) U/10)
        (outside e a blank p)
  refine (graph_risk test _ ?_).trans ?_
  · intro G p hp h
    unfold relativeControl at h
    push_neg at h
    have hm : reference G d H f blank w Y = conditionalMean (slotLaw e a blank p) U := by
      unfold conditionalMean U
      rw [untrimmed w Y hw,vacancy_hit_mean]
      unfold e a
      rw [graph_moment_eq hp,graph_moment_eq hp]
      rfl
    rw [hm,observed_eq hp H f blank hf] at h
    exact ⟨h.1,h.2.le⟩
  have hU (x : Fin d → C) : 0 ≤ U x ∧ U x ≤ 1 :=
    ⟨(scored_range w Y one_pos hw x).1,(scored_range w Y one_pos hw x).2.1⟩
  refine (le_of_eq ?_).trans (outside_relative e a blank U hU hb)
  unfold pairingRisk
  apply congrArg₂ (· / ·)
  · apply sum_congr (congrArg (fun I : Fintype (P8Hardcore.Pairing (Stub n d)) =>
      @univ _ I) (Subsingleton.elim _ _))
    intro p _
    unfold test
    split_ifs <;> rfl
  · exact congrArg (fun I : Fintype (P8Hardcore.Pairing (Stub n d)) =>
      (@Fintype.card _ I:ℝ)) (Subsingleton.elim _ _)

end
end Transition.Vacancy
#print axioms Transition.Vacancy.graph_relative_control
