import Transition.RelaxedAnchorTail
import P8Hardcore.PairingDeletion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace Transition.PairingExposure

noncomputable section
open Classical Finset Real

universe u
variable {A : Type u}

private abbrev Pairing := P8Hardcore.Pairing
private abbrev WithPartner := @P8Hardcore.PairingWith
private abbrev relabel := @P8Hardcore.Pairing.relabel
private abbrev transposition {X : Type u} (x y : X) := @Equiv.swap X (Classical.decEq X) x y

private theorem transposition_eq_swap {X : Type u} [h : DecidableEq X] (x y : X) :
    transposition x y = Equiv.swap x y := by
  unfold transposition
  rw [Subsingleton.elim (Classical.decEq X) h]

abbrev Choice (a : A) := {b : A // b ≠ a}

/-- Completions after two distinct next-partner choices are coupled by a single
transposition. The transposition fixes all labels off those two choices. -/
def partnerFiberSwap (a : A) (b c : Choice a) : WithPartner a b.val ≃ WithPartner a c.val where
  toFun p := ⟨relabel (Equiv.swap b.val c.val) p.val, by
    rw [P8Hardcore.Pairing.relabel_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne b.property.symm c.property.symm, p.property,
      Equiv.swap_apply_left]⟩
  invFun p := ⟨relabel (Equiv.swap b.val c.val) p.val, by
    rw [P8Hardcore.Pairing.relabel_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne b.property.symm c.property.symm, p.property,
      Equiv.swap_apply_right]⟩
  left_inv p := by
    apply Subtype.ext
    simpa only [Equiv.symm_swap] using P8Hardcore.Pairing.relabel_symm (Equiv.swap b.val c.val) p.val
  right_inv p := by
    apply Subtype.ext
    simpa only [Equiv.symm_swap] using P8Hardcore.Pairing.relabel_symm (Equiv.swap b.val c.val) p.val

def pairByPartner (a : A) : Pairing A ≃ Σ b : Choice a, WithPartner a b.val where
  toFun p := ⟨⟨p.val a,p.property.2 a⟩,⟨p,rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b,hb⟩,⟨p,hp⟩⟩
    change p.val a = b at hp
    subst b
    rfl

def finiteMean {X : Type u} [Finite X] (g : X → ℝ) : ℝ :=
  letI : Fintype X := Fintype.ofFinite X
  (∑ x, g x) / Fintype.card X

private theorem finiteMean_eq_sum {X : Type u} [h : Fintype X] (f : X → ℝ) :
    finiteMean f = (∑ x, f x) / Fintype.card X := by
  unfold finiteMean
  simp only [Subsingleton.elim (Fintype.ofFinite X) h]

private theorem finiteMean_congr_eq {X Y : Type u} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) : finiteMean (fun x => f (e x)) = finiteMean f := by
  rw [finiteMean_eq_sum, finiteMean_eq_sum, Fintype.card_congr e, Fintype.sum_equiv e _ _ (by intro x; rfl)]

private theorem finiteMean_mono {X : Type u} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    finiteMean f ≤ finiteMean g := by
  rw [finiteMean_eq_sum, finiteMean_eq_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem finiteMean_mul_left {X : Type u} [Fintype X] (a : ℝ) (f : X → ℝ) :
    finiteMean (fun x => a * f x) = a * finiteMean f := by
  simp only [finiteMean_eq_sum]
  rw [← mul_sum, mul_div_assoc]

private theorem sum_sub_finiteMean {X : Type u} [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∑ x, (f x - finiteMean f) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, finiteMean_eq_sum,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne', sub_self]

private theorem finiteMean_exp_unit {X : Type u} [Fintype X] [Nonempty X]
    (z : X → ℝ) (hz : ∀ x, |z x| ≤ 1) (hs : ∑ x, z x = 0) (t : ℝ) :
    finiteMean (fun x => exp (t * z x)) ≤ exp (t^2/2) := by
  calc
    _ ≤ finiteMean (fun x => cosh t + z x * sinh t) :=
      finiteMean_mono fun x => by rw [mul_comm]; exact exp_mul_le_cosh_add_mul_sinh (hz x) t
    _ = cosh t := by
      rw [finiteMean_eq_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, hs,
        zero_mul, add_zero, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']
    _ ≤ _ := cosh_le_exp_half_sq t

def LipschitzSwitch (f : Pairing A → ℝ) : Prop :=
  ∀ p x y, |f (relabel (transposition x y) p) - f p| ≤ 1

private theorem swap_remaining_val {a b : A}
    (x y z : P8Hardcore.Pairing.WithoutPair a b) :
    (transposition x y z).val = transposition x.val y.val z.val := by
  by_cases hx : z = x
  · simp [hx]
  by_cases hy : z = y
  · simp [hy]
  have hin : transposition x y z = z :=
    @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _) x y z hx hy
  have hout : transposition x.val y.val z.val = z.val :=
    @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _) x.val y.val z.val
      (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h))
  rw [hin, hout]

private theorem deletePairEquiv_symm_relabel {a b : A} (hab : a ≠ b)
    (p : Pairing (P8Hardcore.Pairing.WithoutPair a b))
    (x y : P8Hardcore.Pairing.WithoutPair a b) :
    ((P8Hardcore.Pairing.deletePairEquiv a b hab).symm (relabel (transposition x y) p)).val =
      relabel (transposition x.val y.val) ((P8Hardcore.Pairing.deletePairEquiv a b hab).symm p).val := by
  let e := P8Hardcore.Pairing.deletePairEquiv a b hab
  let p' := e.symm p
  have ha : transposition x.val y.val a = a :=
    Equiv.swap_apply_of_ne_of_ne x.property.1.symm y.property.1.symm
  have hb : transposition x.val y.val b = b :=
    Equiv.swap_apply_of_ne_of_ne x.property.2.symm y.property.2.symm
  have hsym : (transposition x y).symm = transposition x y :=
    @Equiv.symm_swap _ (Classical.decEq _) x y
  have hsym' : (transposition x.val y.val).symm = transposition x.val y.val :=
    @Equiv.symm_swap _ (Classical.decEq _) x.val y.val
  let q : WithPartner a b := ⟨relabel (transposition x.val y.val) p'.val, by
    rw [P8Hardcore.Pairing.relabel_apply, hsym', ha, p'.property, hb]⟩
  change (e.symm (relabel (transposition x y) p)).val = q.val
  apply congrArg Subtype.val
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  ext z
  change ((relabel (transposition x y) p).val z).val = ((e q).val z).val
  rw [P8Hardcore.Pairing.deletePairEquiv_apply, P8Hardcore.Pairing.relabel_apply, hsym]
  change (transposition x y (p.val (transposition x y z))).val =
    (relabel (transposition x.val y.val) p'.val).val z.val
  rw [P8Hardcore.Pairing.relabel_apply, hsym', swap_remaining_val x y (p.val (transposition x y z)),
    ← swap_remaining_val x y z]
  have he := P8Hardcore.Pairing.deletePairEquiv_apply a b hab p' (transposition x y z)
  change ((e p').val (transposition x y z)).val = p'.val.val (transposition x y z).val at he
  rw [show e p' = p from e.apply_symm_apply p] at he
  rw [he]

private theorem deletePair_lip {a b : A} (hab : a ≠ b) {f : Pairing A → ℝ}
    (hf : LipschitzSwitch f) :
    LipschitzSwitch (fun p => f ((P8Hardcore.Pairing.deletePairEquiv a b hab).symm p).val) := by
  intro p x y
  dsimp only
  rw [deletePairEquiv_symm_relabel hab]
  exact hf ((P8Hardcore.Pairing.deletePairEquiv a b hab).symm p).val x.val y.val

section
variable [Fintype A]

def fiberMean (a : A) (b : Choice a) (f : Pairing A → ℝ) : ℝ :=
  finiteMean fun p : WithPartner a b.val => f p.val

theorem finiteMean_eq_partner (a : A) (b : Choice a) (f : Pairing A → ℝ) :
    finiteMean f = finiteMean (fun c : Choice a => fiberMean a c f) := by
  have hc (c : Choice a) : Fintype.card (WithPartner a c.val) = Fintype.card (WithPartner a b.val) :=
    Fintype.card_congr (partnerFiberSwap a c b)
  have ht := Fintype.card_congr (pairByPartner a)
  rw [Fintype.card_sigma] at ht
  simp only [hc, sum_const, card_univ, nsmul_eq_mul] at ht
  simp only [finiteMean_eq_sum, fiberMean, hc]
  rw [← sum_div, div_div, mul_comm (Fintype.card (WithPartner a b.val):ℝ), ht, Nat.cast_mul]
  congr 1
  calc
    _ = ∑ p : Σ b : Choice a, WithPartner a b.val, f p.2.val :=
      Fintype.sum_equiv (pairByPartner a) _ _ (by intro p; rfl)
    _ = _ := by rw [Fintype.sum_sigma]

/-- Conditional means in any two next-partner fibers differ by at most one. -/
theorem fiberMean_sub_le (a : A) (b c : Choice a) (f : Pairing A → ℝ)
    (hf : LipschitzSwitch f) (hn : Nonempty (WithPartner a b.val)) :
    fiberMean a c f - fiberMean a b f ≤ 1 := by
  let e := partnerFiberSwap a b c
  have hc := Fintype.card_congr e
  have hpos : 0 < (Fintype.card (WithPartner a b.val):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : (∑ q : WithPartner a c.val, f q.val) = (∑ p : WithPartner a b.val, f (e p).val) :=
    (Fintype.sum_equiv e _ _ (by intro p; rfl)).symm
  rw [fiberMean, fiberMean, finiteMean_eq_sum, finiteMean_eq_sum, hs, ← hc, ← sub_div, ← sum_sub_distrib,
    div_le_iff₀ hpos, one_mul]
  calc
    _ ≤ ∑ _ : WithPartner a b.val, (1:ℝ) := sum_le_sum fun p _ =>
      (le_abs_self _).trans (hf p.val b.val c.val)
    _ = _ := by simp

theorem fiberMean_sub_global (a : A) (b : Choice a) (f : Pairing A → ℝ)
    (hf : LipschitzSwitch f) (hn : ∀ c : Choice a, Nonempty (WithPartner a c.val)) :
    |fiberMean a b f - finiteMean f| ≤ 1 := by
  have hpos : 0 < (Fintype.card (Choice a):ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
  rw [finiteMean_eq_partner a b, abs_le, finiteMean_eq_sum]
  have hu : (∑ c : Choice a, (fiberMean a b f - 1)) ≤ ∑ c : Choice a, fiberMean a c f := by
    refine sum_le_sum fun c _ => ?_
    linarith only [fiberMean_sub_le a c b f hf (hn c)]
  have hl : (∑ c : Choice a, fiberMean a c f) ≤ ∑ c : Choice a, (fiberMean a b f + 1) := by
    refine sum_le_sum fun c _ => ?_
    linarith only [fiberMean_sub_le a b c f hf (hn b)]
  simp only [sum_const,card_univ,nsmul_eq_mul] at hu hl
  have hu' := (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hu)
  have hl' := (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hl)
  exact ⟨by linarith only [hl'],by linarith only [hu']⟩

end

set_option maxHeartbeats 850000 in
/-- Exposing one real partnership per step gives one centered factor per
deleted pair, through the uniform conditional averages on the residual stubs. -/
theorem finiteMean_pairing_exp_bound (m : ℕ) :
    ∀ {A : Type u} [Fintype A], Fintype.card A = 2*m →
      ∀ (f : Pairing A → ℝ), LipschitzSwitch f → ∀ t : ℝ,
        finiteMean (fun p => exp (t*(f p-finiteMean f))) ≤ exp ((m:ℝ)*(t^2/2)) := by
  induction m with
  | zero =>
    intro A _ hcard f _ t
    haveI : IsEmpty A := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    haveI : Nonempty (Pairing A) := P8Hardcore.Pairing.nonempty_pairing_of_even_card ⟨0, by simp [hcard]⟩
    haveI : Subsingleton (Pairing A) := ⟨fun p q => Subtype.ext (Equiv.ext fun a => isEmptyElim a)⟩
    haveI : Unique (Pairing A) := uniqueOfSubsingleton (Classical.choice ‹Nonempty (Pairing A)›)
    simp [finiteMean_eq_sum]
  | succ m ih =>
    intro A _ hcard f hf t
    haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    let a : A := Classical.choice ‹Nonempty A›
    haveI : Nonempty (Pairing A) := P8Hardcore.Pairing.nonempty_pairing_of_even_card
      ⟨m+1, by simpa only [two_mul] using hcard⟩
    let p : Pairing A := Classical.choice ‹Nonempty (Pairing A)›
    let b : Choice a := ⟨p.val a, p.property.2 a⟩
    haveI : Nonempty (Choice a) := ⟨b⟩
    have hn (c : Choice a) : Nonempty (WithPartner a c.val) :=
      ⟨partnerFiberSwap a b c ⟨p,rfl⟩⟩
    let μ := finiteMean f
    let z := fun c : Choice a => fiberMean a c f - μ
    have hsum : ∑ c, z c = 0 := by
      unfold z μ
      rw [finiteMean_eq_partner a b]
      exact sum_sub_finiteMean (fun c : Choice a => fiberMean a c f)
    have hbranch (c : Choice a) :
        fiberMean a c (fun p => exp (t*(f p-μ))) ≤ exp ((m:ℝ)*(t^2/2)) * exp (t*z c) := by
      let e := P8Hardcore.Pairing.deletePairEquiv a c.val c.property.symm
      let f' := fun p => f (e.symm p).val
      have hres : Fintype.card (P8Hardcore.Pairing.WithoutPair a c.val) = 2*m := by
        rw [P8Hardcore.Pairing.card_withoutPair a c.val c.property.symm, hcard]
        omega
      have hμ : finiteMean f' = fiberMean a c f := finiteMean_congr_eq e.symm (fun p => f p.val)
      have hcond := ih hres f' (deletePair_lip c.property.symm hf) t
      have hcond' : fiberMean a c (fun p => exp (t*(f p-fiberMean a c f))) ≤ exp ((m:ℝ)*(t^2/2)) := by
        calc
          _ = finiteMean (fun p => exp (t*(f' p-fiberMean a c f))) :=
            (finiteMean_congr_eq e.symm (fun p => exp (t*(f p.val-fiberMean a c f)))).symm
          _ = finiteMean (fun p => exp (t*(f' p-finiteMean f'))) :=
            congrArg (fun μ' => finiteMean (fun p => exp (t*(f' p-μ')))) hμ.symm
          _ ≤ _ := hcond
      calc
        _ = exp (t*z c) * fiberMean a c (fun p => exp (t*(f p-fiberMean a c f))) := by
          change finiteMean (fun p : WithPartner a c.val => exp (t*(f p.val-μ))) = exp (t*z c) *
            finiteMean (fun p : WithPartner a c.val => exp (t*(f p.val-fiberMean a c f)))
          rw [← finiteMean_mul_left]
          apply congrArg (finiteMean (X := WithPartner a c.val))
          funext p
          rw [← exp_add]
          congr 1
          unfold z
          ring
        _ ≤ _ := by
          rw [mul_comm (exp ((m:ℝ)*(t^2/2)))]
          exact mul_le_mul_of_nonneg_left hcond' (exp_nonneg _)
    calc
      _ = finiteMean (fun c : Choice a => fiberMean a c (fun p => exp (t*(f p-μ)))) :=
        finiteMean_eq_partner a b _
      _ ≤ exp ((m:ℝ)*(t^2/2)) * finiteMean (fun c => exp (t*z c)) := by
        rw [← finiteMean_mul_left]
        exact finiteMean_mono hbranch
      _ ≤ exp ((m:ℝ)*(t^2/2)) * exp (t^2/2) := mul_le_mul_of_nonneg_left
        (finiteMean_exp_unit z (fun c => fiberMean_sub_global a c f hf hn) hsum t) (exp_nonneg _)
      _ = _ := by rw [← exp_add, Nat.cast_succ]; congr 1; ring

section SwitchDistance
open Relaxed

variable {n d : ℕ} {E : Transition.Pairing n d → Prop}

set_option maxHeartbeats 850000 in
theorem finiteMean_switchDist_exp (he : Even (n*d)) (hE : ∃ p, E p) (t : ℝ) :
    finiteMean (fun p : Transition.Pairing n d =>
      exp (t*((switchDist hE p:ℝ) - pairAvg fun q => (switchDist hE q:ℝ)))) ≤
      exp ((n:ℝ)*d*t^2/4) := by
  obtain ⟨m,hm⟩ := he
  let e := pairingEquiv n d
  let f := fun p : Pairing (Stub n d) => (switchDist hE (e.symm p):ℝ)
  have hlip : LipschitzSwitch f := by
    intro p x y
    change |(switchDist hE (e.symm (relabel (transposition x y) p)):ℝ) -
      (switchDist hE (e.symm p):ℝ)| ≤ 1
    rw [transposition_eq_swap]
    have h := switchDist_lip hE (e.symm p) x y
    unfold relabelFn at h
    have hp : pairingEquiv n d (e.symm p) = p := e.apply_symm_apply p
    rwa [hp] at h
  have hcard : Fintype.card (Stub n d) = 2*m := by simpa [two_mul] using hm
  have hh : finiteMean f = pairAvg (fun p => (switchDist hE p:ℝ)) :=
    (finiteMean_congr_eq e.symm (fun p => (switchDist hE p:ℝ))).trans (finiteMean_eq_sum _)
  have hc : (n:ℝ)*d = 2*m := by exact_mod_cast (show n*d = 2*m by omega)
  have hmgf := finiteMean_pairing_exp_bound m hcard f hlip t
  calc
    _ = finiteMean (fun p => exp (t*(f p - pairAvg fun q => (switchDist hE q:ℝ)))) :=
      (finiteMean_congr_eq e.symm
        (fun p => exp (t*((switchDist hE p:ℝ) - pairAvg fun q => (switchDist hE q:ℝ))))).symm
    _ = finiteMean (fun p => exp (t*(f p - finiteMean f))) :=
      congrArg (fun μ => finiteMean (fun p => exp (t*(f p-μ)))) hh.symm
    _ ≤ exp ((m:ℝ)*(t^2/2)) := hmgf
    _ = _ := by rw [hc]; congr 1; ring

/-- The pairing-switch lower tail in §3. The denominator is `n*d`, since
the exposure has exactly `n*d/2` centered increments bounded by one. -/
theorem switchDist_zero_azuma (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hE : ∃ p, E p) :
    uniformFunctionPairingProb n d (fun p => switchDist hE p = 0) ≤
      exp (-(pairAvg fun p => (switchDist hE p:ℝ))^2 / (n*d)) := by
  let μ := pairAvg (fun p => (switchDist hE p:ℝ))
  let t := -(2*μ)/((n:ℝ)*d)
  have hD : 0 < (n:ℝ)*d := by positivity
  have hprob : uniformFunctionPairingProb n d (fun p => switchDist hE p = 0) ≤
      finiteMean (fun p => exp (t*(switchDist hE p:ℝ))) := by
    rw [pairingProb_as_mean, ← finiteMean_eq_sum]
    exact finiteMean_mono fun p => by
      by_cases hp : switchDist hE p = 0
      · simp [hp]
      · rw [if_neg hp]
        positivity
  calc
    _ ≤ finiteMean (fun p => exp (t*(switchDist hE p:ℝ))) := hprob
    _ = exp (t*μ) * finiteMean (fun p => exp (t*((switchDist hE p:ℝ)-μ))) := by
      rw [← finiteMean_mul_left]
      congr 1
      ext p
      rw [← exp_add]
      congr 1
      ring
    _ ≤ exp (t*μ) * exp ((n:ℝ)*d*t^2/4) :=
      mul_le_mul_of_nonneg_left (finiteMean_switchDist_exp he hE t) (exp_nonneg _)
    _ = _ := by
      rw [← exp_add]
      congr 1
      change t*μ + (n:ℝ)*d*t^2/4 = -μ^2/((n:ℝ)*d)
      unfold t
      field_simp [hD.ne']
      ring

theorem switchDist_upper_azuma (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hE : ∃ p, E p)
    {r : ℝ} (hr : 0 ≤ r) :
    let μ := pairAvg (fun p => (switchDist hE p:ℝ))
    uniformFunctionPairingProb n d (fun p => r ≤ (switchDist hE p:ℝ) - μ) ≤
      exp (-r^2/((n:ℝ)*d)) := by
  intro μ
  let t := (2*r)/((n:ℝ)*d)
  have ht : 0 ≤ t := by unfold t; positivity
  have hD : 0 < (n:ℝ)*d := by positivity
  have hprob : uniformFunctionPairingProb n d (fun p => r ≤ (switchDist hE p:ℝ) - μ) * exp (t*r) ≤
      finiteMean (fun p => exp (t*((switchDist hE p:ℝ)-μ))) := by
    rw [pairingProb_as_mean, ← finiteMean_eq_sum]
    rw [mul_comm, ← finiteMean_mul_left]
    exact finiteMean_mono fun p => by
      by_cases hp : r ≤ (switchDist hE p:ℝ) - μ
      · rw [if_pos hp, mul_one]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ht)
      · simp [hp, exp_nonneg]
  rw [← le_div_iff₀ (exp_pos (t*r))] at hprob
  refine hprob.trans ?_
  calc
    _ ≤ exp ((n:ℝ)*d*t^2/4) / exp (t*r) :=
      div_le_div_of_nonneg_right (finiteMean_switchDist_exp he hE t) (exp_nonneg _)
    _ = _ := by
      rw [← exp_sub]
      congr 1
      unfold t
      field_simp [hD.ne']
      ring

theorem switchDist_mean_sq_le_neg_log (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (hE : ∃ p, E p) {q : ℝ} (hq : 0 < q) (hqE : q ≤ uniformFunctionPairingProb n d E) :
    (pairAvg fun p => (switchDist hE p:ℝ))^2 ≤ -((n:ℝ)*d)*Real.log q := by
  have h := hqE.trans ((pairingProb_mono (switchDist_zero hE)).trans
    (switchDist_zero_azuma hn hd he hE))
  have hlog := Real.log_le_log hq h
  rw [Real.log_exp] at hlog
  have hh := (le_div_iff₀ (show 0 < (n:ℝ)*d by positivity)).mp hlog
  linarith only [hh]

end SwitchDistance

/-- §3, lines 657–667, with the mean written as the uniform finite sum. -/
def AzumaSwitchDistance : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d → Even (n*d) → ∀ E : Transition.Pairing n d → Prop,
    ∀ hE : ∃ p, E p,
      let μ := (∑ p : Transition.Pairing n d, (Relaxed.switchDist hE p:ℝ)) /
        Fintype.card (Transition.Pairing n d)
      uniformFunctionPairingProb n d (fun p => Relaxed.switchDist hE p = 0) ≤
        exp (-μ^2/((n:ℝ)*d)) ∧
      ∀ r : ℝ, 0 ≤ r →
        uniformFunctionPairingProb n d (fun p => r ≤ (Relaxed.switchDist hE p:ℝ)-μ) ≤
          exp (-r^2/((n:ℝ)*d))

theorem azuma_switch_distance_proved : AzumaSwitchDistance := by
  intro n d hn hd he E hE
  exact ⟨switchDist_zero_azuma hn hd he hE, fun _ hr => switchDist_upper_azuma hn hd he hE hr⟩

end
end Transition.PairingExposure

#print axioms Transition.PairingExposure.fiberMean_sub_global
#print axioms Transition.PairingExposure.finiteMean_pairing_exp_bound
#print axioms Transition.PairingExposure.switchDist_zero_azuma
#print axioms Transition.PairingExposure.switchDist_upper_azuma
#print axioms Transition.PairingExposure.switchDist_mean_sq_le_neg_log
#print axioms Transition.PairingExposure.azuma_switch_distance_proved
