import Transition.GeometryVacancyControl

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {C : Type} [Fintype C]

def graphExcess (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ) (M : ℝ) :=
  (univ.filter fun j : Outside H => M < vertexVacancy G w j.val).card

theorem graph_excess_eq {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)}
    (hp : Realizes G p) (H : Finset (Fin n)) (f : Fin n → C) (blank : C)
    (hf : ∀ i ∉ H, f i = blank) (w : C → ℝ) (M : ℝ) :
    graphExcess G H (w ∘ f) M =
      excessCount w M (outside (splitSlots H d) (vertexColor H d f) blank p) := by
  simp only [graphExcess,excessCount,rareCount,excess,graph_vacancy hp H f blank hf w]

def countControl (d : ℕ) (H : Finset (Fin n)) (f : Fin n → C)
    (blank : C) (w : C → ℝ) (M q k : ℝ) (G : Graph n) :=
  exp (-(1.486*d*graphMoment G d H f blank w))/M^2 ≤ q →
    (graphExcess G H (w ∘ f) M:ℝ) ≤ k

theorem graph_count_control [NeZero d]
    (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514)
    {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (q k : ℝ) :
    simpleAndFailureProbability d n (countControl d H f blank w M q k) ≤
      ((Fintype.card (Outside H × Fin d):ℝ)+1)^Fintype.card C *
        exp (Fintype.card (Outside H)*q*exp t-t*k) := by
  let e := splitSlots H d
  let a := vertexColor H d f
  let test := fun p => exp (-(1.486*d*expectation (slotLaw e a blank p) w))/M^2 ≤ q ∧
      k < (excessCount w M (outside e a blank p):ℝ)
  refine (graph_risk test _ ?_).trans ?_
  · intro G p hp hb
    unfold countControl at hb
    push_neg at hb
    unfold test e a
    rw [graph_moment_eq hp, ← graph_excess_eq hp H f blank hf]
    exact hb
  refine (le_of_eq ?_).trans (outside_exceptional e a blank w hw hM ht q k)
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
#print axioms Transition.Vacancy.graph_count_control
