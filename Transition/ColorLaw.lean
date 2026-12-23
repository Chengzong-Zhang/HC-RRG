import Transition.ColorCounts
import Transition.PairingRelabel

namespace Transition
noncomputable section
open Classical Finset
variable {A C K : Type*} [Fintype A] [Fintype C] [Fintype K]

def colorWeight (u : C → ℝ) (g : A → C) : ℝ := ∏ a, u (g a)

theorem colorWeight_counts (u : C → ℝ) (g : A → C) :
    colorWeight u g = ∏ c, u c ^ colorCount g c := by
  calc
    _ = ∏ x : Σ c, {a // g a = c}, u (g x.2.val) :=
      (Fintype.prod_equiv (Equiv.sigmaFiberEquiv g) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply prod_congr rfl
      intro c _
      calc
        _ = ∏ _ : {a // g a = c}, u c := prod_congr rfl fun a _ => congrArg u a.property
        _ = _ := by simp only [prod_const, card_univ, colorCount]

theorem probability_relabel_color_bound (f : A → C) (test : (A → C) → Prop) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A
    (∑ e : Equiv.Perm A, if test (f ∘ e) then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm A) ≤
      ((Fintype.card A : ℝ)+1)^Fintype.card C *
        ∑ g : A → C, if test g then colorWeight u g else 0 := by
  dsimp only
  let u := fun c => (colorCount f c : ℝ) / Fintype.card A
  let T (g : A → C) := if test g then (1:ℝ) else 0
  let θ := (∏ c, u c ^ colorCount f c)
  let D := ((Fintype.card A : ℝ)+1)^Fintype.card C
  have hD : 0 < D := by dsimp [D]; positivity
  have hcount : (1:ℝ)/D ≤ Fintype.card (Colorings f) * θ := by
    simpa only [D,θ,u,countMass,sum_colorCount,colorings_card,card_univ] using
      countMass_ge (univ : Finset C) (colorCount f)
  have hsum : θ * ∑ g : Colorings f, T g.val ≤
      ∑ g : A → C, if test g then colorWeight u g else 0 := by
    let E : Colorings f ↪ (A → C) := Function.Embedding.subtype _
    calc
      _ = ∑ g ∈ univ.map E, if test g then colorWeight u g else 0 := by
        rw [mul_sum, sum_map]
        refine sum_congr rfl fun g _ => ?_
        change θ * T g.val = if test g.val then colorWeight u g.val else 0
        rw [colorWeight_counts, ← g.property]
        dsimp only [T, θ]
        split <;> simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => by
        split
        · exact prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact le_rfl
  change (∑ e : Equiv.Perm A, T (f ∘ e)) / _ ≤ D * _
  rw [uniform_relabel_colors]
  have hF : (0:ℝ) < Fintype.card (Colorings f) := by
    letI : Nonempty (Colorings f) := ⟨⟨f,rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hF).mpr
  have h₁ := (div_le_iff₀ hD).mp hcount
  have h₂ : 0 ≤ ∑ g : Colorings f, T g.val :=
    sum_nonneg fun _ _ => by dsimp only [T]; split <;> positivity
  calc
    _ = 1 * ∑ g : Colorings f, T g.val := (one_mul _).symm
    _ ≤ (Fintype.card (Colorings f) * θ * D) * ∑ g : Colorings f, T g.val :=
      mul_le_mul_of_nonneg_right h₁ h₂
    _ = D * (θ * ∑ g : Colorings f, T g.val) * Fintype.card (Colorings f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hD.le) hF.le

def flipPairing (K : Type*) : P8Hardcore.Pairing (K × Bool) :=
  ⟨Equiv.prodCongr (Equiv.refl K)
      ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩,
    fun x => Prod.ext rfl (Bool.not_not _), fun x h => by
      have hh := congrArg Prod.snd h
      change (!x.2) = x.2 at hh
      cases x with
      | mk k b => cases b <;> cases hh⟩

def pairingTransport (e : A ≃ K) : P8Hardcore.Pairing A ≃ P8Hardcore.Pairing K :=
  e.permCongr.subtypeEquiv fun p => by
    change (Function.Involutive p ∧ ∀ x, p x ≠ x) ↔
      (Function.Involutive (e ∘ p ∘ e.symm) ∧
        ∀ x, e (p (e.symm x)) ≠ x)
    constructor
    · rintro ⟨hp,hf⟩
      exact ⟨fun x => by simp [Function.comp_def,hp _], fun x hx =>
        hf (e.symm x) (e.injective (hx.trans (e.apply_symm_apply x).symm))⟩
    · rintro ⟨hp,hf⟩
      refine ⟨fun a => e.injective ?_,fun a h => hf (e a) ?_⟩
      · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hp (e a)
      · rw [Equiv.symm_apply_apply,h]

end
end Transition
