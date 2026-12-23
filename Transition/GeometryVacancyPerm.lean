import Transition.ColorLaw
namespace Transition.Vacancy
noncomputable section
open Classical Finset
variable {A B E C : Type}

def extPerm (e : B ⊕ E ≃ A) (σ : Equiv.Perm E) : Equiv.Perm A :=
  e.symm.trans ((Equiv.sumCongr (Equiv.refl B) σ).trans e)

def stubColor (e : B ⊕ E ≃ A) (f : B → C) (blank : C) (x : A) :=
  Sum.elim f (fun _ => blank) (e.symm x)

def outside (e : B ⊕ E ≃ A) (f : B → C) (blank : C) (p : P8Hardcore.Pairing A) :=
  fun i : E => stubColor e f blank (p.val (e (.inr i)))

theorem stubColor_ext (e : B ⊕ E ≃ A) (f : B → C) (blank : C)
    (σ : Equiv.Perm E) (x : A) :
    stubColor e f blank ((extPerm e σ).symm x) = stubColor e f blank x := by
  simp only [stubColor,extPerm,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  cases e.symm x <;> rfl

theorem outside_relabel (e : B ⊕ E ≃ A) (f : B → C) (blank : C)
    (p : P8Hardcore.Pairing A) (σ : Equiv.Perm E) :
    outside e f blank (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) =
      outside e f blank p ∘ σ := by
  funext i
  simp only [outside,P8Hardcore.Pairing.relabel_apply,stubColor_ext,Equiv.symm_symm,
    Function.comp_apply]
  simp [extPerm]

def relabelEquiv (σ : Equiv.Perm A) : Equiv.Perm (P8Hardcore.Pairing A) where
  toFun p := P8Hardcore.Pairing.relabel σ p
  invFun p := P8Hardcore.Pairing.relabel σ.symm p
  left_inv p := P8Hardcore.Pairing.relabel_symm σ p
  right_inv p := P8Hardcore.Pairing.relabel_symm σ.symm p

variable [Fintype A] [Fintype E] [Fintype C]

theorem outside_condition (e : B ⊕ E ≃ A) (f : B → C) (blank : C)
    (test : P8Hardcore.Pairing A → (E → C) → Prop)
    (hinv : ∀ p σ, test (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) = test p) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ p : P8Hardcore.Pairing A,
      let u := fun c => (colorCount (outside e f blank p) c:ℝ)/Fintype.card E
      (∑ g : E → C, if test p g then colorWeight u g else 0) ≤ r) :
    (∑ p : P8Hardcore.Pairing A, if test p (outside e f blank p) then (1:ℝ) else 0) /
      Fintype.card (P8Hardcore.Pairing A) ≤ ((Fintype.card E:ℝ)+1)^Fintype.card C*r := by
  let F (p : P8Hardcore.Pairing A) (x : E → C) := if test p x then (1:ℝ) else 0
  let D := ((Fintype.card E:ℝ)+1)^Fintype.card C
  have hD : 0 ≤ D := by unfold D; positivity
  have h₁ (p : P8Hardcore.Pairing A) :
      (∑ σ : Equiv.Perm E, F p (outside e f blank p ∘ σ))/Fintype.card (Equiv.Perm E) ≤ D*r :=
    (probability_relabel_color_bound (outside e f blank p) (test p)).trans
      (mul_le_mul_of_nonneg_left (h p) hD)
  have h₂ (σ : Equiv.Perm E) :
      (∑ p : P8Hardcore.Pairing A, F p (outside e f blank p ∘ σ)) =
        ∑ p : P8Hardcore.Pairing A, F p (outside e f blank p) :=
    Fintype.sum_equiv (relabelEquiv (extPerm e σ).symm) _ _
      (fun p => by
        change F p _ = F (P8Hardcore.Pairing.relabel (extPerm e σ).symm p)
          (outside e f blank (P8Hardcore.Pairing.relabel (extPerm e σ).symm p))
        unfold F
        rw [hinv,outside_relabel])
  have h₃ := sum_le_sum (s:=univ) (fun p _ => h₁ p)
  rw [← sum_div,sum_comm,sum_congr rfl (fun σ _ => h₂ σ),
    sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (Fintype.card_pos (α:=Equiv.Perm E)).ne')] at h₃
  by_cases hA : Fintype.card (P8Hardcore.Pairing A) = 0
  · rw [hA,Nat.cast_zero,div_zero]
    exact mul_nonneg hD hr
  · rw [mul_comm (Fintype.card (P8Hardcore.Pairing A):ℝ)] at h₃
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA))).mpr h₃

end
end Transition.Vacancy
#print axioms Transition.Vacancy.outside_condition
