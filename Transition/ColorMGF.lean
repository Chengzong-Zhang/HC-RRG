import Transition.ColorLaw

namespace Transition
noncomputable section
open Classical Finset Real
variable {A C K : Type*} [Fintype A] [Fintype C] [Fintype K]

/-- Conditioning on all label counts bounds any nonnegative statistic by
its product-law expectation times the reciprocal of the count mass. -/
theorem relabel_color_mean_le (f : A → C) (F : (A → C) → ℝ)
    (hF : ∀ g, 0 ≤ F g) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A
    (∑ e : Equiv.Perm A, F (f ∘ e)) / Fintype.card (Equiv.Perm A) ≤
      ((Fintype.card A : ℝ)+1)^Fintype.card C *
        ∑ g : A → C, colorWeight u g * F g := by
  dsimp only
  let u := fun c => (colorCount f c : ℝ) / Fintype.card A
  let θ := ∏ c, u c ^ colorCount f c
  let D := ((Fintype.card A : ℝ)+1)^Fintype.card C
  have hD : 0 < D := by dsimp [D]; positivity
  have hcount : (1:ℝ)/D ≤ Fintype.card (Colorings f) * θ := by
    simpa only [D,θ,u,countMass,sum_colorCount,colorings_card,card_univ] using
      countMass_ge (univ : Finset C) (colorCount f)
  have hsum : θ * ∑ g : Colorings f, F g.val ≤
      ∑ g : A → C, colorWeight u g * F g := by
    let E : Colorings f ↪ (A → C) := Function.Embedding.subtype _
    calc
      _ = ∑ g ∈ univ.map E, colorWeight u g * F g := by
        rw [mul_sum, sum_map]
        refine sum_congr rfl fun g _ => ?_
        change θ * F g.val = colorWeight u g.val * F g.val
        rw [colorWeight_counts, ← g.property]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ =>
        mul_nonneg (prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hF g)
  rw [uniform_relabel_colors]
  have hcard : (0:ℝ) < Fintype.card (Colorings f) := by
    letI : Nonempty (Colorings f) := ⟨⟨f,rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hcard).mpr
  have h₁ := (div_le_iff₀ hD).mp hcount
  have h₂ : 0 ≤ ∑ g : Colorings f, F g.val := sum_nonneg fun g _ => hF g.val
  calc
    _ = 1 * ∑ g : Colorings f, F g.val := (one_mul _).symm
    _ ≤ (Fintype.card (Colorings f) * θ * D) * ∑ g : Colorings f, F g.val :=
      mul_le_mul_of_nonneg_right h₁ h₂
    _ = D * (θ * ∑ g : Colorings f, F g.val) * Fintype.card (Colorings f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hD.le) hcard.le

def colorScore (f : A → C) (q : C → C → ℝ) (p : P8Hardcore.Pairing A) :=
  (∑ x, q (f x) (f (p.val x))) / 2

theorem colorScore_transport (f : A → C) (q : C → C → ℝ) (e : K ≃ A)
    (p : P8Hardcore.Pairing K) :
    colorScore (f ∘ e) q p = colorScore f q (pairingTransport e p) := by
  apply congrArg (· / (2:ℝ))
  exact Fintype.sum_equiv e _ _ (fun x => by
    change q (f (e x)) (f (e (p.val x))) =
      q (f (e x)) (f (e (p.val (e.symm (e x)))))
    rw [Equiv.symm_apply_apply])

theorem flip_colorScore (g : K × Bool → C) (q : C → C → ℝ)
    (hq : ∀ a b, q a b = q b a) :
    colorScore g q (flipPairing K) = ∑ k, q (g (k,false)) (g (k,true)) := by
  unfold colorScore
  rw [Fintype.sum_prod_type]
  have h (k : K) : (∑ b : Bool, q (g (k,b)) (g ((flipPairing K).val (k,b)))) =
      2*q (g (k,false)) (g (k,true)) := by
    rw [Fintype.sum_bool]
    change q (g (k,true)) (g (k,false)) + q (g (k,false)) (g (k,true)) = _
    rw [hq (g (k,true)) (g (k,false)),two_mul]
  simp only [h, ← mul_sum]
  ring

theorem independent_pair_mgf (u : C → ℝ) (q : C → C → ℝ)
    (hq : ∀ a b, q a b = q b a) :
    (∑ g : K × Bool → C, colorWeight u g * exp (colorScore g q (flipPairing K))) =
      (∑ c : C × C, u c.1*u c.2 * exp (q c.1 c.2))^Fintype.card K := by
  let e : (K × Bool → C) ≃ (K → C × C) :=
    ⟨fun g k => (g (k,false),g (k,true)),
     fun h p => if p.2 then (h p.1).2 else (h p.1).1,
     fun g => funext fun ⟨k,b⟩ => by cases b <;> rfl,
     fun h => funext fun k => Prod.ext rfl rfl⟩
  let w (c : C × C) := u c.1*u c.2 * exp (q c.1 c.2)
  rw [Fintype.sum_equiv e _ (fun g => ∏ k, w (g k)) ?_,
    ← Fintype.prod_sum,prod_const,card_univ]
  intro g
  rw [flip_colorScore g q hq,exp_sum, colorWeight, Fintype.prod_prod_type, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => by simp [w,e,Fintype.prod_bool,mul_comm]

theorem colorScore_relabel (f : A → C) (q : C → C → ℝ) (e : Equiv.Perm A)
    (p : P8Hardcore.Pairing A) :
    colorScore f q (P8Hardcore.Pairing.relabel e p) = colorScore (f ∘ e) q p := by
  apply congrArg (· / (2:ℝ))
  apply Fintype.sum_equiv e.symm
  intro x
  simp only [P8Hardcore.Pairing.relabel_apply, Function.comp_apply, Equiv.apply_symm_apply]

def averageColorScore (f : A → C) (q : C → C → ℝ) : ℝ :=
  (∑ p : P8Hardcore.Pairing A, exp (colorScore f q p)) / Fintype.card (P8Hardcore.Pairing A)

theorem averageColorScore_transport (f : A → C) (q : C → C → ℝ) (e : K ≃ A) :
    averageColorScore (f ∘ e) q = averageColorScore f q := by
  unfold averageColorScore
  exact congrArg₂ (· / ·)
    (Fintype.sum_equiv (pairingTransport e) _ _
      (fun p => congrArg exp (colorScore_transport f q e p)))
    (congrArg (fun m : ℕ => (m:ℝ)) (Fintype.card_congr (pairingTransport e)))

theorem averageColorScore_flip (f : K × Bool → C) (q : C → C → ℝ) :
    averageColorScore f q =
      (∑ e : Equiv.Perm (K × Bool), exp (colorScore (f ∘ e) q (flipPairing K))) /
        Fintype.card (Equiv.Perm (K × Bool)) := by
  unfold averageColorScore
  have hr := uniform_relabel (flipPairing K) (fun p => exp (colorScore f q p))
  refine hr.symm.trans ?_
  apply congrArg₂ (· / ·)
  · exact sum_congr (congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => @univ _ I)
      (Subsingleton.elim _ _)) (fun e _ => congrArg exp (colorScore_relabel f q e _))
  · exact congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => (@Fintype.card _ I:ℝ))
      (Subsingleton.elim _ _)

set_option maxHeartbeats 1600000 in
theorem pairing_color_mgf_pairs (f : K × Bool → C) (q : C → C → ℝ)
    (hq : ∀ a b, q a b = q b a) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card (K × Bool)
    averageColorScore f q ≤
      ((Fintype.card (K × Bool):ℝ)+1)^Fintype.card C *
        (∑ c : C × C, u c.1 * u c.2 * exp (q c.1 c.2))^Fintype.card K := by
  dsimp only
  rw [averageColorScore_flip]
  have ht := relabel_color_mean_le f (fun g => exp (colorScore g q (flipPairing K)))
    (fun _ => (exp_pos _).le)
  dsimp only at ht
  refine (le_of_eq ?_).trans (ht.trans_eq ?_)
  · apply congrArg₂ (· / ·)
    · exact sum_congr (congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => @univ _ I)
        (Subsingleton.elim _ _)) (fun _ _ => rfl)
    · exact congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => (@Fintype.card _ I:ℝ))
        (Subsingleton.elim _ _)
  · let u (c : C) := (colorCount f c:ℝ)/Fintype.card (K × Bool)
    apply congrArg (((Fintype.card (K × Bool):ℝ)+1)^Fintype.card C * ·)
    refine Eq.trans ?_ (independent_pair_mgf (K:=K) u q hq)
    exact sum_congr (congrArg (fun I : Fintype (K × Bool → C) => @univ _ I)
      (Subsingleton.elim _ _)) (fun _ _ => rfl)

set_option maxHeartbeats 1800000 in
theorem pairing_color_mgf (f : A → C) (q : C → C → ℝ)
    (hq : ∀ a b, q a b = q b a) (he : Even (Fintype.card A)) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A
    (∑ p : P8Hardcore.Pairing A, exp (colorScore f q p)) / Fintype.card (P8Hardcore.Pairing A) ≤
      ((Fintype.card A:ℝ)+1)^Fintype.card C *
        (∑ c : C × C, u c.1 * u c.2 * exp (q c.1 c.2))^(Fintype.card A/2) := by
  dsimp only
  let J := Fin (Fintype.card A / 2)
  have hc : Fintype.card (J × Bool) = Fintype.card A := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    obtain ⟨m,hm⟩ := he
    omega
  let e : J × Bool ≃ A := Fintype.equivOfCardEq hc
  have hcount : colorCount (f ∘ e) = colorCount f := by
    funext c
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have hJ : Fintype.card J = Fintype.card A / 2 := Fintype.card_fin _
  have h := pairing_color_mgf_pairs (f ∘ e) q hq
  dsimp only at h
  rw [averageColorScore_transport f q e,hc,hcount,hJ] at h
  exact h

end
end Transition
