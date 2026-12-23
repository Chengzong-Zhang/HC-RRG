import P8Hardcore.PairingChernoff

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*} [Fintype A]

/-- The factor one half counts each paired edge just once for symmetric q. -/
def totalWeight (q : A → A → ℝ) (p : Pairing A) : ℝ :=
  (∑ a, q a (p.val a)) / 2

def partnerMean (q : A → A → ℝ) : ℝ :=
  ∑ a, ∑ b, if a ≠ b then q a b / (2 * ((Fintype.card A : ℝ) - 1)) else 0

private theorem sum_by_partner (q : A → A → ℝ) (a : A) (p : Pairing A)
    (f : Pairing A → ℝ) :
    q a (p.val a) * f p = ∑ b, if p.val a = b then q a b * f p else 0 := by
  symm
  rw [Finset.sum_eq_single (p.val a)]
  · rw [if_pos rfl]
  · exact fun b _ hb => if_neg hb.symm
  · simp

private theorem force_weighted_sum (a b : A) (hab : a ≠ b)
    (q : A → A → ℝ) (f : Pairing A → ℝ) :
    (∑ p, (if p.val a = b then q a b * f p else 0) / 2) =
      q a b / (2 * ((Fintype.card A : ℝ) - 1)) *
        ∑ p, f (partnerEquiv a b hab p).2.val := by
  have hN : 1 < Fintype.card A := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨a, b, hab⟩⟩
  have hN' : 1 < (Fintype.card A : ℝ) := by exact_mod_cast hN
  rw [forcePair_sum a b hab (fun p => f p.val)]
  have he : (∑ p : Pairing A, (if p.val a = b then q a b * f p else 0) / 2) =
      (q a b / 2) * ∑ p : PairingWith a b, f p.val := by
    have hF : (∑ p : PairingWith a b, f p.val) = ∑ p, if p.val a = b then f p else 0 := by
      simpa only [Finset.subtype_univ, Finset.sum_filter] using
        Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun p : Pairing A => p.val a = b) f
    rw [hF, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by split <;> ring
  rw [he]
  field_simp [sub_ne_zero.mpr hN'.ne']
  ring

/-- A pairing's weight can be moved onto the force-one-edge summation,
with the exact partner probability as coefficient. -/
theorem totalWeight_mul_sum (q : A → A → ℝ) (f : Pairing A → ℝ) :
    (∑ p, totalWeight q p * f p) =
      ∑ a, ∑ b, if hab : a ≠ b then
        q a b / (2 * ((Fintype.card A : ℝ) - 1)) * ∑ p, f (partnerEquiv a b hab p).2.val
      else 0 := by
  have hs (p : Pairing A) : totalWeight q p * f p =
      ∑ a, ∑ b, (if p.val a = b then q a b * f p else 0) / 2 := by
    unfold totalWeight
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [sum_by_partner q a p f, Finset.sum_div]
  simp only [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a ≠ b
  · rw [dif_pos hab]
    exact force_weighted_sum a b hab q f
  · have he : a = b := not_ne_iff.mp hab
    subst b
    rw [dif_neg hab]
    exact Finset.sum_eq_zero fun p _ => by rw [if_neg (p.property.2 a), zero_div]

/-- The expectation of the total weight under the uniform pairing law. -/
theorem totalWeight_sum_eq_partnerMean (q : A → A → ℝ) :
    (∑ p, totalWeight q p) = (Fintype.card (Pairing A) : ℝ) * partnerMean q := by
  have h := totalWeight_mul_sum q (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [h, partnerMean]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp_all [mul_comm]

/-- The centered total weight is paired with the increment of an arbitrary
test function under the forced-edge switch. -/
theorem centeredTotalWeight_mul_sum (q : A → A → ℝ) (f : Pairing A → ℝ) :
    (∑ p, (totalWeight q p - partnerMean q) * f p) =
      ∑ a, ∑ b, if hab : a ≠ b then
        q a b / (2 * ((Fintype.card A : ℝ) - 1)) *
          ∑ p, (f (partnerEquiv a b hab p).2.val - f p)
      else 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [totalWeight_mul_sum, partnerMean]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a ≠ b
  · simp only [dif_pos hab, if_pos hab, Finset.sum_sub_distrib]
    ring
  · simp [hab]

def centeredPairingMGF (q : A → A → ℝ) (a : ℝ) : ℝ :=
  finiteMGF (fun _ => 1 / (Fintype.card (Pairing A) : ℝ))
    (fun p => totalWeight q p - partnerMean q) a

/-- Derivative of the centered MGF expressed through conditioning on
one paired edge. The remaining concentration input is a switch bound. -/
theorem centeredPairingMGF_derivative (q : A → A → ℝ) (a : ℝ) :
    let f (p : Pairing A) := Real.exp (a * (totalWeight q p - partnerMean q))
    HasDerivAt (centeredPairingMGF q)
      ((1 / (Fintype.card (Pairing A) : ℝ)) *
        ∑ i, ∑ j, if hij : i ≠ j then
          q i j / (2 * ((Fintype.card A : ℝ) - 1)) *
            ∑ p, (f (partnerEquiv i j hij p).2.val - f p)
        else 0) a := by
  intro f
  have hd := finiteMGF_derivative (fun _ : Pairing A => 1 / (Fintype.card (Pairing A) : ℝ))
    (fun p => totalWeight q p - partnerMean q) a
  rw [← Finset.mul_sum, centeredTotalWeight_mul_sum q f] at hd
  exact hd

end
end P8Hardcore.Pairing
