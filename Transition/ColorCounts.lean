import Transition.Multicolor
import Mathlib.Data.Fintype.Perm

namespace Transition
noncomputable section
open Classical Finset
variable {A C : Type*} [Fintype A] [Fintype C]

def colorCount (f : A → C) (c : C) := Fintype.card {a : A // f a = c}

theorem sum_colorCount (f : A → C) : ∑ c, colorCount f c = Fintype.card A := by
  unfold colorCount
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

/-- A relabeling of positions preserving the assigned colors is exactly a
family of bijections between corresponding fibers. -/
def colorPermEquiv (f g : A → C) :
    {e : Equiv.Perm A // g ∘ e = f} ≃
      ((c : C) → {a : A // f a = c} ≃ {a : A // g a = c}) where
  toFun e c :=
    e.val.subtypeEquiv fun a => by
      change f a = c ↔ (g ∘ e.val) a = c
      rw [e.property]
  invFun E :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
        ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g)),
      funext fun a => (E (f a) ⟨a,rfl⟩).property⟩
  left_inv e := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv E := by
    funext c
    apply Equiv.ext
    intro x
    obtain ⟨a, rfl⟩ := x
    rfl

theorem card_colorPerm (f g : A → C) (h : colorCount f = colorCount g) :
    Fintype.card {e : Equiv.Perm A // g ∘ e = f} =
      ∏ c, (colorCount f c).factorial := by
  rw [Fintype.card_congr (colorPermEquiv f g), Fintype.card_pi]
  apply prod_congr rfl
  intro c _
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (congrFun h c))]
  rfl

abbrev Colorings (f : A → C) := {g : A → C // colorCount f = colorCount g}

def relabelColor (f : A → C) (e : Equiv.Perm A) : Colorings f :=
  ⟨f ∘ e, funext fun c => Fintype.card_congr
    (e.symm.subtypeEquiv fun a => by simp [Function.comp_def])⟩

theorem card_colorFiber (f : A → C) (g : Colorings f) :
    Fintype.card {e : Equiv.Perm A // relabelColor f e = g} =
      ∏ c, (colorCount f c).factorial := by
  have h : Fintype.card {e : Equiv.Perm A // relabelColor f e = g} =
      Fintype.card {e : Equiv.Perm A // f ∘ e = g.val} :=
    Fintype.card_congr ((Equiv.refl _).subtypeEquiv
      fun e => by
        change relabelColor f e = g ↔ (relabelColor f e).val = g.val
        exact ⟨congrArg Subtype.val, Subtype.ext⟩)
  rw [h, card_colorPerm _ _ g.property.symm, ← g.property]

theorem colorings_card (f : A → C) :
    Fintype.card (Colorings f) = Nat.multinomial univ (colorCount f) := by
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (relabelColor f))
  rw [Fintype.card_sigma, Fintype.card_perm] at hc
  simp only [card_colorFiber, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hc
  have hs := Nat.multinomial_spec univ (colorCount f)
  rw [sum_colorCount] at hs
  have hp : 0 < ∏ c, (colorCount f c).factorial :=
    Finset.prod_pos fun c _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hp ((mul_comm _ _).trans (hc.trans hs.symm))

theorem uniform_relabel_colors (f : A → C) (F : (A → C) → ℝ) :
    (∑ e : Equiv.Perm A, F (f ∘ e)) / Fintype.card (Equiv.Perm A) =
      (∑ g : Colorings f, F g.val) / Fintype.card (Colorings f) := by
  let K := ∏ c, (colorCount f c).factorial
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (Finset.prod_pos fun c _ => Nat.factorial_pos _)
  have h (G : Colorings f → ℝ) :
      (∑ e : Equiv.Perm A, G (relabelColor f e)) = (K:ℝ) * ∑ g, G g := by
    rw [← sum_fiberwise' univ (relabelColor f) G,mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_const,nsmul_eq_mul,← Fintype.card_subtype,card_colorFiber]
  have hc := h (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one] at hc
  change (∑ e : Equiv.Perm A, (fun g : Colorings f => F g.val) (relabelColor f e)) / _ = _
  rw [h (fun g => F g.val),hc,mul_div_mul_left _ _ hK.ne']

end
end Transition
