import Transition.GeometryVacancyBlock

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {A B C E : Type} [Fintype B] [Fintype C] [Fintype E]

theorem empirical_moment [Nonempty E] (f : E → C) (r : C → ℝ) :
    Fintype.card E * expectation (empirical f) r = ∑ i, r (f i) := by
  have hm : (Fintype.card E:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold expectation empirical
  rw [mul_sum]
  refine (sum_congr rfl (g:=fun c => (∑ _ : {i // f i = c}, r c)) ?_).trans ?_
  · intro c _
    dsimp only
    rw [← mul_assoc,mul_div_cancel₀ _ hm,sum_const,card_univ,nsmul_eq_mul]
    rfl
  · calc
      _ = ∑ x : Σ c, {i // f i = c}, r x.1 := (Fintype.sum_sigma _).symm
      _ = _ := Fintype.sum_equiv (Equiv.sigmaFiberEquiv f) _ _ (fun x => congrArg r x.2.property.symm)

def outFlag (e : B ⊕ E ≃ A) (x : A) : ℝ := Sum.elim (fun _ => 0) (fun _ => 1) (e.symm x)

theorem outside_moment [Fintype A] [Nonempty E]
    (e : B ⊕ E ≃ A) (f : B → C) (blank : C) (p : P8Hardcore.Pairing A)
    (r : C → ℝ) (hb : r blank = 0) :
    Fintype.card E * expectation (empirical (outside e f blank p)) r =
      ∑ b, outFlag e (p.val (e (.inl b)))*r (f b) := by
  rw [empirical_moment]
  let F (x : A) := outFlag e x * r (stubColor e f blank (p.val x))
  let G (x : A) := outFlag e (p.val x) * r (stubColor e f blank x)
  calc
    _ = ∑ x : B ⊕ E, F (e x) := by
      rw [Fintype.sum_sum_type]
      simp [F,outFlag,outside]
    _ = ∑ x : A, F x := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ x : A, G x := Fintype.sum_equiv p.val _ _ (fun x => by
      dsimp only [F,G]
      rw [p.property.1 x])
    _ = ∑ x : B ⊕ E, G (e x) := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp [G,stubColor,hb]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.outside_moment
