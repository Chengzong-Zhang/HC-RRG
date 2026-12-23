import Transition.ColorPairing
import Transition.ColorMGF
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {A C K : Type} [Fintype A] [Fintype C] [Fintype K]

omit [Fintype C] in
theorem color_product_transport (u : C → ℝ) (f : A → C) (e : K ≃ A) :
    colorWeight u (f ∘ e) = colorWeight u f :=
  Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem tilt_relabel (f : A → C) (test : (A → C) → Prop)
    (t : C → ℝ) (ht : ∀ c, 0 ≤ t c) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A * t c
    ((∑ e : Equiv.Perm A, if test (f ∘ e) then (1:ℝ) else 0) /
        Fintype.card (Equiv.Perm A)) * colorWeight t f ≤
      ((Fintype.card A : ℝ)+1)^Fintype.card C *
        ∑ g : A → C, if test g then colorWeight u g else 0 := by
  have h := relabel_color_mean_le f (fun g => if test g then colorWeight t g else 0)
    (fun g => by dsimp only; split; exact prod_nonneg fun _ _ => ht _; exact le_rfl)
  dsimp only at h ⊢
  rw [div_mul_eq_mul_div,sum_mul]
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · apply congrArg (· / (Fintype.card (Equiv.Perm A):ℝ))
    refine sum_congr rfl fun g _ => ?_
    rw [color_product_transport]
    split <;> simp
  · apply congrArg (((Fintype.card A:ℝ)+1)^Fintype.card C * ·)
    refine sum_congr rfl fun g _ => ?_
    split
    · exact (prod_mul_distrib).symm
    · exact mul_zero _

theorem tilt_color_pairs (f : K × Bool → C) (ok : C → C → Prop)
    (hs : ∀ x y, ok x y ↔ ok y x)
    (t : C → ℝ) (ht : ∀ c, 0 ≤ t c) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card (K × Bool) * t c
    averageColorAccept f ok * colorWeight t f ≤
      ((Fintype.card (K × Bool) : ℝ)+1)^Fintype.card C *
        (∑ c : C × C, if ok c.1 c.2 then u c.1 * u c.2 else 0)^Fintype.card K := by
  dsimp only
  rw [averageColorAccept_flip f ok hs]
  have h := tilt_relabel f (acceptPairs ok) t ht
  dsimp only at h
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · apply congrArg (· * colorWeight t f)
    apply congrArg₂ (· / ·)
    · exact sum_congr (congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => @univ _ I)
        (Subsingleton.elim _ _)) (fun _ _ => rfl)
    · exact congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => (@Fintype.card _ I:ℝ))
        (Subsingleton.elim _ _)
  · let u (c : C) := (colorCount f c:ℝ)/Fintype.card (K × Bool)*t c
    apply congrArg (((Fintype.card (K × Bool):ℝ)+1)^Fintype.card C * ·)
    refine Eq.trans ?_ (independent_pair_mass (K:=K) u ok)
    exact sum_congr (congrArg (fun I : Fintype (K × Bool → C) => @univ _ I)
      (Subsingleton.elim _ _)) (fun _ _ => if_congr Iff.rfl rfl rfl)

theorem tilt_color_even (f : A → C) (ok : C → C → Prop)
    (hs : ∀ x y, ok x y ↔ ok y x) (he : Even (Fintype.card A))
    (t : C → ℝ) (ht : ∀ c, 0 ≤ t c) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A * t c
    averageColorAccept f ok * colorWeight t f ≤
      ((Fintype.card A : ℝ)+1)^Fintype.card C *
        (∑ c : C × C, if ok c.1 c.2 then u c.1 * u c.2 else 0)^(Fintype.card A/2) := by
  dsimp only
  let J := Fin (Fintype.card A/2)
  have hc : Fintype.card (J × Bool) = Fintype.card A := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    obtain ⟨m,hm⟩ := he
    omega
  let e : J × Bool ≃ A := Fintype.equivOfCardEq hc
  have hcount : colorCount (f ∘ e) = colorCount f := by
    funext c
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have hb := tilt_color_pairs (f ∘ e) ok hs t ht
  dsimp only at hb
  have hcard : Fintype.card J = Fintype.card A/2 := Fintype.card_fin _
  rw [averageColorAccept_transport f ok e,color_product_transport,hc,hcount,hcard] at hb
  exact hb
end
end Transition.Relaxed
