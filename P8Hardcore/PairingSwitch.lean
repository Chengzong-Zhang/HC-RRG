import P8Hardcore.PairingMoments

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*} [Fintype A]

theorem totalWeight_relabel (q : A → A → ℝ) (e : Equiv.Perm A) (p : Pairing A) :
    totalWeight q (relabel e p) = (∑ x, q (e x) (e (p.val x))) / 2 := by
  unfold totalWeight
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ (fun x => by rw [relabel_apply, Equiv.symm_apply_apply])

/-- The weight change under a forced pair is the sum of the two added
weights minus the sum of the two removed weights. The no-change case
also satisfies the identity. -/
theorem totalWeight_forcePair_sub (q : A → A → ℝ) (hq : ∀ x y, q x y = q y x)
    (a b : A) (hab : a ≠ b) (p : Pairing A) :
    totalWeight q (partnerEquiv a b hab p).2.val - totalWeight q p =
      q a b + q (p.val a) (p.val b) - q a (p.val a) - q b (p.val b) := by
  let c := p.val a
  let d := p.val b
  let e := Equiv.swap b c
  have hca : c ≠ a := p.property.2 a
  have hdb : d ≠ b := p.property.2 b
  have hdc : d ≠ c := fun h => hab (p.val.injective h).symm
  have hpc : p.val c = a := p.property.1 a
  have hpd : p.val d = b := p.property.1 b
  change totalWeight q (relabel e p) - totalWeight q p = _
  rw [totalWeight_relabel]
  unfold totalWeight
  change _ = q a b + q c d - q a c - q b d
  by_cases hbc : b = c
  · have he : e = Equiv.refl A := by simp only [e, hbc, Equiv.swap_self]
    have hd : d = a := by change p.val b = a; rwa [hbc]
    simp only [he, Equiv.refl_apply, sub_self, hbc, hd, hca]
    rw [hq c a]
    ring
  have hda : d ≠ a := fun h => hbc (hpd.symm.trans (congrArg p.val h))
  have hea : e a = a := Equiv.swap_apply_of_ne_of_ne hab hca.symm
  have hed : e d = d := Equiv.swap_apply_of_ne_of_ne hdb hdc
  have heb : e b = c := Equiv.swap_apply_left _ _
  have hec : e c = b := Equiv.swap_apply_right _ _
  let R (x : A) := q (e x) (e (p.val x)) - q x (p.val x)
  let S : Finset A := {a, b, c, d}
  have hS : (∑ x ∈ S, R x) = ∑ x, R x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by simpa [S] using hx
    have hxb : p.val x ≠ b := fun h => hx'.2.2.2 (p.val.injective (h.trans hpd.symm))
    have hxc : p.val x ≠ c := fun h => hx'.1 (p.val.injective h)
    have h₁ : e x = x := Equiv.swap_apply_of_ne_of_ne hx'.2.1 hx'.2.2.1
    have h₂ : e (p.val x) = p.val x := Equiv.swap_apply_of_ne_of_ne hxb hxc
    simp only [R, h₁, h₂, sub_self]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  change (∑ x, R x) / 2 = _
  rw [← hS]
  have haS : a ∉ ({b, c, d} : Finset A) := by simp [hab, hca.symm, hda.symm]
  have hbS : b ∉ ({c, d} : Finset A) := by simp [hbc, hdb.symm]
  have hcS : c ∉ ({d} : Finset A) := by simp [hdc.symm]
  dsimp only [S]
  rw [Finset.sum_insert haS, Finset.sum_insert hbS, Finset.sum_insert hcS, Finset.sum_singleton]
  dsimp only [R]
  rw [hea, heb, hec, hed, hpc, hpd,
    show p.val a = c from rfl, show p.val b = d from rfl]
  simp only [hea, heb, hec, hed]
  rw [hq b a, hq c a, hq d c, hq d b]
  ring

theorem forcePair_positive_increment_le (q : A → A → ℝ) (hq : ∀ x y, q x y = q y x)
    (hq₀ : ∀ x y, 0 ≤ q x y) (p : Pairing A) (a b : A) (hab : a ≠ b) :
    max 0 (totalWeight q (partnerEquiv a b hab p).2.val - totalWeight q p) ≤
      q a b + q (p.val a) (p.val b) := by
  rw [totalWeight_forcePair_sub q hq a b hab p]
  exact max_le (add_nonneg (hq₀ _ _) (hq₀ _ _))
    (by linarith only [hq₀ a (p.val a), hq₀ b (p.val b)])

def forceIncrement (q : A → A → ℝ) (p : Pairing A) (a b : A) : ℝ :=
  if hab : a ≠ b then totalWeight q (partnerEquiv a b hab p).2.val - totalWeight q p else 0

def pairCoefficient (q : A → A → ℝ) (a b : A) : ℝ :=
  if a ≠ b then q a b / (2 * ((Fintype.card A : ℝ) - 1)) else 0

def pairVarianceProxy (q : A → A → ℝ) : ℝ :=
  (∑ a, ∑ b, (q a b)^2) / (2 * ((Fintype.card A : ℝ) - 1))

/-- The positive increments, weighted by the coefficients in the MGF
identity, are bounded by twice the pairing variance proxy. -/
theorem forcePair_increment_budget (q : A → A → ℝ) (hq : ∀ x y, q x y = q y x)
    (hq₀ : ∀ x y, 0 ≤ q x y) (hN : 1 < (Fintype.card A : ℝ)) (p : Pairing A) :
    (∑ a, ∑ b, pairCoefficient q a b * max 0 (forceIncrement q p a b)) ≤
      2 * pairVarianceProxy q := by
  let D := 2 * ((Fintype.card A : ℝ) - 1)
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr hN)
  let T (a b : A) := q a b ^ 2 + (q a b ^ 2 + q (p.val a) (p.val b) ^ 2) / 2
  have hT (a b : A) : 0 ≤ T a b :=
    add_nonneg (sq_nonneg _) (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
  have hp (a b : A) : pairCoefficient q a b * max 0 (forceIncrement q p a b) ≤ T a b / D := by
    by_cases hab : a ≠ b
    · simp only [pairCoefficient, if_pos hab, forceIncrement, dif_pos hab]
      change q a b / D * _ ≤ _
      refine (mul_le_mul_of_nonneg_left (forcePair_positive_increment_le q hq hq₀ p a b hab)
        (div_nonneg (hq₀ a b) hD.le)).trans ?_
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hD.le
      dsimp only [T]
      nlinarith only [sq_nonneg (q a b - q (p.val a) (p.val b))]
    · simp only [pairCoefficient, if_neg hab, zero_mul]
      exact div_nonneg (hT a b) hD.le
  have he : (∑ a, ∑ b, q (p.val a) (p.val b) ^ 2) = ∑ a, ∑ b, q a b ^ 2 := by
    exact (Equiv.sum_comp p.val (fun a => ∑ b, q a (p.val b) ^ 2)).trans
      (Finset.sum_congr rfl fun a _ => Equiv.sum_comp p.val (fun b => q a b ^ 2))
  calc
    _ ≤ ∑ a, ∑ b, T a b / D := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hp a b
    _ = _ := by
      simp only [T, ← Finset.sum_div, Finset.sum_add_distrib, he, pairVarianceProxy]
      change ((∑ a, ∑ b, q a b ^ 2) +
        ((∑ a, ∑ b, q a b ^ 2) + (∑ a, ∑ b, q a b ^ 2)) / 2) / D = _
      ring

end
end P8Hardcore.Pairing
