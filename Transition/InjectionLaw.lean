import Transition.ResidualSampling
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Transition
noncomputable section
open Classical
variable {A : Type*} [Fintype A] (U C : Set A)

abbrev PairingsInto := {p : PairingOn A // ∀ x ∈ U, p.val x ∈ C}

def injectionOfPairing (p : PairingsInto U C) : U ↪ C :=
  ⟨fun x => ⟨p.val.val x, p.property x x.property⟩,
    fun _ _ h => Subtype.ext (p.val.property.1.injective (congrArg Subtype.val h))⟩

def injectionFiberEquiv (f : U ↪ C) :
    {p : PairingsInto U C // injectionOfPairing U C p = f} ≃
      {p : PairingOn A // MatchesInjection U C f p} where
  toFun p := ⟨p.val.val, fun x => congrArg (fun g : U ↪ C => (g x).val) p.property⟩
  invFun p := ⟨⟨p.val, fun x hx => p.property ⟨x,hx⟩ ▸ (f ⟨x,hx⟩).property⟩,
    Function.Embedding.ext fun x => Subtype.ext (p.property x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Conditional on every stub in U matching into a disjoint pool C, the
map into the pool is exactly uniform over injections. -/
theorem uniform_partner_injection (hUC : Disjoint U C) [Nonempty (PairingsInto U C)]
    (f : (U ↪ C) → ℝ) :
    (∑ p : PairingsInto U C, f (injectionOfPairing U C p)) / Fintype.card (PairingsInto U C) =
      (∑ g : U ↪ C, f g) / Fintype.card (U ↪ C) := by
  let p₀ : PairingsInto U C := Classical.arbitrary _
  let i₀ := injectionOfPairing U C p₀
  let k := Fintype.card {p : PairingsInto U C // injectionOfPairing U C p = i₀}
  have hk : (0:ℝ) < k := by
    letI : Nonempty {p : PairingsInto U C // injectionOfPairing U C p = i₀} := ⟨⟨p₀,rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcard (g : U ↪ C) : Fintype.card {p : PairingsInto U C // injectionOfPairing U C p = g} = k :=
    (Fintype.card_congr (injectionFiberEquiv U C g)).trans
      ((injection_fibers_equinumerous U C hUC g i₀).trans
        (Fintype.card_congr (injectionFiberEquiv U C i₀)).symm)
  have hsum (F : (U ↪ C) → ℝ) :
      (∑ p : PairingsInto U C, F (injectionOfPairing U C p)) =
        (k:ℝ) * ∑ g : U ↪ C, F g := by
    rw [← Finset.sum_fiberwise' Finset.univ (injectionOfPairing U C) F,Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,hcard]
  have hc := hsum (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one] at hc
  rw [hsum,hc,mul_div_mul_left _ _ hk.ne']

theorem uniform_partner_injection_of_equiv {Q : Type*} [Fintype Q] [Nonempty Q]
    (e : Q ≃ PairingsInto U C) (hUC : Disjoint U C) (F : (U ↪ C) → ℝ) :
    (∑ q : Q, F (injectionOfPairing U C (e q))) / Fintype.card Q =
      (∑ g : U ↪ C, F g) / Fintype.card (U ↪ C) := by
  letI : Nonempty (PairingsInto U C) := ⟨e (Classical.arbitrary Q)⟩
  rw [Fintype.card_congr e]
  rw [Fintype.sum_equiv e _ (fun r => F (injectionOfPairing U C r)) (fun _ => rfl)]
  exact uniform_partner_injection U C hUC F

end
end Transition
