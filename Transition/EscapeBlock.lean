import Transition.GeometryVacancyBlock
import Transition.MarkBlocks

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {A B C E K : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype K]
  {d : ℕ}

theorem color_marginal (e : A ↪ E) (p : C → ℝ) (hp : ∑ c, p c = 1)
    (F : (A → C) → ℝ) :
    (∑ g : E → C, colorWeight p g * F (g ∘ e)) =
      ∑ y : A → C, colorWeight p y * F y := by
  let B' := {x : E // x ∉ Set.range e}
  let m : A ⊕ B' ≃ E := markEmbedEquiv e
  let q : (E → C) ≃ (A → C) × (B' → C) :=
    { toFun := fun g => (g ∘ e,fun u => g (m (.inr u)))
      invFun := fun z => Sum.elim z.1 z.2 ∘ m.symm
      left_inv := by
        intro g
        funext v
        obtain ⟨a,rfl⟩ := m.surjective v
        simp only [Function.comp_apply,Equiv.symm_apply_apply]
        cases a <;> rfl
      right_inv := by
        intro z
        apply Prod.ext
        · funext i
          change Sum.elim z.1 z.2 (m.symm (m (.inl i))) = z.1 i
          rw [Equiv.symm_apply_apply]
          rfl
        · funext j
          simp only [Function.comp_apply,Equiv.symm_apply_apply]
          rfl }
  have he (g : E → C) :
      colorWeight p g = colorWeight p (q g).1 * colorWeight p (q g).2 := by
    unfold colorWeight
    rw [← Equiv.prod_comp m (fun i => p (g i)),Fintype.prod_sum_type]
    rfl
  have hm : ∑ y : B' → C, colorWeight p y = 1 := by
    unfold colorWeight
    rw [← Fintype.prod_sum (fun _ : B' => p)]
    simp [hp]
  rw [Fintype.sum_equiv q _ (fun z => colorWeight p z.1 * F z.1 * colorWeight p z.2)
    (fun g => by
      rw [he]
      exact mul_right_comm _ _ _),Fintype.sum_prod_type]
  simp only [← mul_sum,hm,mul_one]

theorem additive_lower (p U : A → ℝ) (hp : P8Hardcore.IsProbability p)
    (hU : ∀ x, 0 ≤ U x) {v δ y : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ)
    (h₂ : expectation p (fun a => U a^2) ≤ v) (hy : y ≤ expectation p U-δ) :
    (∑ g : K → A, if (∑ i, U (g i)) ≤ Fintype.card K*y then colorWeight p g else 0) ≤
      exp (-(Fintype.card K:ℝ)*δ^2/(2*v)) := by
  let t := δ/v
  let k : ℝ := Fintype.card K
  have ht : 0 ≤ t := by unfold t; positivity
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hb : (∑ g : K → A, if (∑ i, U (g i)) ≤ k*y then colorWeight p g else 0) ≤
      exp (t*(k*y))*(∑ g : K → A, ∏ j, p (g j)*exp (-(t*U (g j)))) := by
    rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [prod_mul_distrib,← exp_sum,← mul_left_comm,← exp_add,sum_neg_distrib,← mul_sum]
    split_ifs with h
    · have h₁ := one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h ht))
      simpa only [mul_one,sub_eq_add_neg,colorWeight] using
        mul_le_mul_of_nonneg_left h₁ (prod_nonneg (s:=univ) fun j _ => hp.1 (g j))
    · exact mul_nonneg (prod_nonneg fun _ _ => hp.1 _) (exp_nonneg _)
  refine hb.trans ?_
  rw [← Fintype.prod_sum (fun _ : K => fun a => p a*exp (-(t*U a))),prod_const,card_univ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun a _ => mul_nonneg (hp.1 a) (exp_nonneg _))
    (nonneg_exp_tilt p U hp.1 hU hp.2 t ht) _) (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  change t*(k*y)+k*(-(t*expectation p U)+t^2/2*expectation p (fun a => U a^2)) ≤ -k*δ^2/(2*v)
  have he : t*(k*(expectation p U-δ))+k*(-(t*expectation p U)+t^2/2*v) = -k*δ^2/(2*v) := by
    unfold t
    field_simp
    ring
  rw [← he]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hk) ht)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₂ (by positivity))) hk)

theorem candidate_lower (e : (K × Fin d) ↪ E) (p : C → ℝ) (U : (Fin d → C) → ℝ)
    (hp : P8Hardcore.IsProbability p) (hU : ∀ x, 0 ≤ U x) {v δ y : ℝ}
    (hv : 0 < v) (hδ : 0 ≤ δ)
    (h₂ : expectation (colorWeight p) (fun a => U a^2) ≤ v)
    (hy : y ≤ expectation (colorWeight p) U-δ) :
    (∑ g : E → C, if (∑ i, U (fun j => g (e (i,j)))) ≤ Fintype.card K*y
      then colorWeight p g else 0) ≤ exp (-(Fintype.card K:ℝ)*δ^2/(2*v)) := by
  let F := fun g : K × Fin d → C =>
    if (∑ i, U (fun j => g (i,j))) ≤ Fintype.card K*y then (1:ℝ) else 0
  let q : (K × Fin d → C) ≃ (K → Fin d → C) :=
    ⟨fun g i j => g (i,j),fun x p => x p.1 p.2,fun _ => rfl,fun _ => rfl⟩
  have h := additive_lower (K:=K) (colorWeight p) U
    ⟨fun _ => prod_nonneg (fun _ _ => hp.1 _),block_mass p hp.2⟩ hU hv hδ h₂ hy
  refine (le_of_eq ?_).trans h
  calc
    _ = ∑ g : E → C, colorWeight p g * F (g ∘ e) := by
      simp only [F,mul_ite,mul_one,mul_zero,Function.comp_apply]
    _ = _ := by
      rw [color_marginal e p hp.2 F]
      apply Finset.sum_equiv q (fun i => by simp)
      intro g _
      have he : colorWeight p g = colorWeight (colorWeight p) (q g) := Fintype.prod_prod_type _
      rw [he]
      simp only [F,mul_ite,mul_one,mul_zero]
      rfl

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.candidate_lower
