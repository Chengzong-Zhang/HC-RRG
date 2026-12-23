import Transition.GeometryVacancyGrid

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {C : Type} [Fintype C] {b : ℝ}

/-- Shift the product by an additive floor before applying the relative tail. -/
def shiftedVacancy (w : C → ℝ) (b : ℝ) (x : Fin d → C) :=
  (vacancy (fun c => 1-w c) x + b)/2

theorem shifted_mean (p w : C → ℝ) (hp : ∑ i, p i = 1) :
    conditionalMean (d:=d) p (shiftedVacancy w b) =
      (expectation p (fun c => 1-w c)^d+b)/2 := by
  rw [← vacancy_mean]
  unfold conditionalMean expectation shiftedVacancy
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,← sum_mul,block_mass p hp,one_mul]

omit [Fintype C] in
theorem shifted_range (w : C → ℝ) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (x : Fin d → C) :
    0 ≤ shiftedVacancy w b x ∧ shiftedVacancy w b x ≤ 1 := by
  have h₀ (i : Fin d) (_ : i ∈ univ) : 0 ≤ 1-w (x i) := sub_nonneg.mpr (hw _).2
  have hu : vacancy (fun c => 1-w c) x ≤ 1 :=
    prod_le_one h₀ (fun i _ => sub_le_self _ (hw _).1)
  have hl : 0 ≤ vacancy (fun c => 1-w c) x := prod_nonneg h₀
  unfold shiftedVacancy
  exact ⟨by positivity,by linarith⟩

def shiftedControl (d : ℕ) (H : Finset (Fin n)) (f : Fin n → C)
    (blank : C) (w : C → ℝ) (b : ℝ) (G : Graph n) :=
  let q := graphMoment G d H f blank (fun c => 1-w c)
  |(∑ i : Outside H, vertexVacancy G (w ∘ f) i.val)-Fintype.card (Outside H)*q^d| ≤
    Fintype.card (Outside H)*((q^d+b)/10)

theorem graph_shifted_control [NeZero d]
    (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    simpleAndFailureProbability d n (shiftedControl d H f blank w b) ≤
      ((Fintype.card (Outside H × Fin d):ℝ)+1)^Fintype.card C *
        (2*exp (-(Fintype.card (Outside H):ℝ)*(b/2)/440)) := by
  let e := splitSlots H d
  let a := vertexColor H d f
  let U := shiftedVacancy (d:=d) w b
  let test := fun p => b/2 ≤ conditionalMean (slotLaw e a blank p) U ∧
      blockDeviation (slotLaw e a blank p) U (conditionalMean (slotLaw e a blank p) U/10)
        (outside e a blank p)
  refine (graph_risk test _ ?_).trans ?_
  · intro G p hp h
    let q := graphMoment G d H f blank (fun c => 1-w c)
    have hm : conditionalMean (slotLaw e a blank p) U = (q^d+b)/2 := by
      unfold U
      rw [shifted_mean (slotLaw e a blank p) w (empirical_sum _)]
      unfold e a q
      rw [graph_moment_eq hp]
    have hq : 0 ≤ q := by
      unfold q
      rw [← graph_moment_eq hp]
      exact sum_nonneg (fun c _ => mul_nonneg (by unfold slotLaw empirical; positivity)
        (sub_nonneg.mpr (hw c).2))
    have hev (i : Outside H) :
        U (fun j => outside e a blank p (i,j)) = (vertexVacancy G (w ∘ f) i.val+b)/2 := by
      unfold U shiftedVacancy
      rw [graph_vacancy hp H f blank hf w i]
    unfold test blockDeviation
    rw [hm]
    refine ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_left (pow_nonneg hq _)) (by norm_num),?_⟩
    unfold conditionalMean at hm
    rw [hm]
    simp only [hev,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    change ¬ |(∑ i : Outside H, vertexVacancy G (w ∘ f) i.val)-Fintype.card (Outside H)*q^d| ≤
      Fintype.card (Outside H)*((q^d+b)/10) at h
    rcases lt_abs.mp (lt_of_not_ge h) with h|h
    · exact le_trans (by linarith only [h]) (le_abs_self _)
    · exact le_trans (by linarith only [h]) (neg_le_abs _)
  refine (le_of_eq ?_).trans (outside_relative e a blank U (shifted_range w hw hb hb')
    (by positivity : 0 < b/2))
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
#print axioms Transition.Vacancy.graph_shifted_control
