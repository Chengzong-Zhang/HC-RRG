import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

namespace HC_RRG.Response

open Filter Finset
open scoped Topology

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]

def center (mass f : V → ℝ) : ℝ := (∑ i, mass i * f i) / ∑ i, mass i

def spread (mass f : V → ℝ) : ℝ := ∑ i, mass i * (f i - center mass f) ^ 2

def energy (ends : E → V × V) (conductance : E → ℝ) (f : V → ℝ) : ℝ :=
  ∑ e, conductance e * (f (ends e).1 - f (ends e).2) ^ 2

theorem center_cancel (mass f : V → ℝ) (hmass : (∑ i, mass i) ≠ 0) :
    ∑ i, mass i * (f i - center mass f) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, center]
  rw [mul_div_cancel₀ _ hmass, sub_self]

theorem spread_add_center_cost (mass f : V → ℝ) (hmass : (∑ i, mass i) ≠ 0) (z : ℝ) :
    (∑ i, mass i * (f i - z) ^ 2) =
      spread mass f + (∑ i, mass i) * (z - center mass f) ^ 2 := by
  unfold spread
  rw [sum_mul, ← sum_add_distrib, ← sub_eq_zero, ← sum_sub_distrib]
  calc
    _ = ∑ i, (mass i * (f i - center mass f)) * (2 * (center mass f - z)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [← sum_mul, center_cancel mass f hmass, zero_mul]

theorem spread_hasDerivAt (mass : ℝ → V → ℝ) (f : V → ℝ) {b : ℝ}
    {massRate : V → ℝ} (hmass : (∑ i, mass b i) ≠ 0)
    (hd : ∀ i, HasDerivAt (fun t => mass t i) (massRate i) b) :
    HasDerivAt (fun t => spread (mass t) f)
      (∑ i, massRate i * (f i - center (mass b) f) ^ 2) b := by
  have hcenter := ((HasDerivAt.sum fun i (_ : i ∈ (univ : Finset V)) =>
      (hd i).mul_const (f i)).div
      (HasDerivAt.sum fun i (_ : i ∈ (univ : Finset V)) => hd i) hmass)
  let cr := ((∑ i, massRate i * f i) * (∑ i, mass b i) -
    (∑ i, mass b i * f i) * (∑ i, massRate i)) / (∑ i, mass b i) ^ 2
  change HasDerivAt (fun t => center (mass t) f) cr b at hcenter
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (univ : Finset V)) =>
    (hd i).mul (((hasDerivAt_const b (f i)).sub hcenter).pow 2)
  convert hsum using 1
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply,
    Pi.one_apply, Pi.zero_apply, Nat.cast_ofNat]
  symm
  calc
    _ = (∑ i, massRate i * (f i - center (mass b) f) ^ 2) +
        (∑ i, mass b i * (f i - center (mass b) f)) * (-2 * cr) := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [center_cancel _ _ hmass, zero_mul, add_zero]

omit [Fintype V] in
theorem energy_hasDerivAt (ends : E → V × V) (conductance : ℝ → E → ℝ) (f : V → ℝ)
    {b : ℝ} {conductanceRate : E → ℝ}
    (hd : ∀ e, HasDerivAt (fun t => conductance t e) (conductanceRate e) b) :
    HasDerivAt (fun t => energy ends (conductance t) f)
      (∑ e, conductanceRate e * (f (ends e).1 - f (ends e).2) ^ 2) b :=
  HasDerivAt.sum fun e _ => (hd e).mul_const _

/-- At a differentiability point, every maximizing quotient has the same
derivative as the envelope, including when the maximizer is nonunique. -/
theorem deriv_of_contact {J Q : ℝ → ℝ} {b q : ℝ}
    (hJ : DifferentiableAt ℝ J b) (hQ : HasDerivAt Q q b)
    (hcontact : J b = Q b) (hdom : Q ≤ᶠ[𝓝 b] J) : deriv J b = q := by
  have hmin : IsLocalMin (fun t => J t - Q t) b := by
    filter_upwards [hdom] with t ht
    change J b - Q b ≤ J t - Q t
    rw [hcontact, sub_self]
    exact sub_nonneg.mpr ht
  have hz : deriv J b - q = 0 := by
    rw [← (hJ.hasDerivAt.sub hQ).deriv]
    exact hmin.deriv_eq_zero
  exact sub_eq_zero.mp hz

/-- The contribution of the masses to the logarithmic derivative of the
centered variance is the average of their logarithmic derivatives. -/
theorem log_spread_hasDerivAt (mass : ℝ → V → ℝ) (f : V → ℝ) {b : ℝ}
    {r : V → ℝ} (hmass : (∑ i, mass b i) ≠ 0) (hs : 0 < spread (mass b) f)
    (hd : ∀ i, HasDerivAt (fun t => mass t i) (mass b i * r i) b) :
    HasDerivAt (fun t => Real.log (spread (mass t) f))
      ((∑ i, (mass b i * (f i - center (mass b) f) ^ 2) * r i) / spread (mass b) f) b := by
  convert (spread_hasDerivAt mass f hmass hd).log hs.ne' using 2
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype V] in
/-- The contribution of the conductances is the analogous average with
edge-energy weights. -/
theorem log_energy_hasDerivAt (ends : E → V × V) (conductance : ℝ → E → ℝ) (f : V → ℝ)
    {b : ℝ} {r : E → ℝ} (he : 0 < energy ends (conductance b) f)
    (hd : ∀ e, HasDerivAt (fun t => conductance t e) (conductance b e * r e) b) :
    HasDerivAt (fun t => Real.log (energy ends (conductance t) f))
      ((∑ e, (conductance b e * (f (ends e).1 - f (ends e).2) ^ 2) * r e) /
        energy ends (conductance b) f) b := by
  convert (energy_hasDerivAt ends conductance f hd).log he.ne' using 2
  apply sum_congr rfl
  intro e _
  ring

omit [Fintype E] in
theorem abs_weighted_average_le (a f : V → ℝ) {C : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hpos : 0 < ∑ i, a i) (hf : ∀ i, |f i| ≤ C) :
    |(∑ i, a i * f i) / (∑ i, a i)| ≤ C := by
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |∑ i, a i * f i| ≤ ∑ i, |a i * f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, a i * C := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (ha i)]
      exact mul_le_mul_of_nonneg_left (hf i) (ha i)
    _ = C * ∑ i, a i := by rw [← sum_mul, mul_comm]

end
end HC_RRG.Response

#print axioms HC_RRG.Response.spread_hasDerivAt
#print axioms HC_RRG.Response.deriv_of_contact
