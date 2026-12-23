import P8Hardcore.Clock
import P8Hardcore.Mixing

namespace P8Hardcore
noncomputable section
open Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The negative birth-death generator. Each single-site conditional
expectation has clock rate 1 + u(v), so births have rate u(v) and deaths rate 1. -/
def negativeGenerator (u : V → ℝ) (g : State G → ℝ) (X : State G) : ℝ :=
  ∑ v, (1 + u v) * (g X - step (siteKernel G u v) g X)

private theorem site_step_pair (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (v : V) (B : State G) (ha : Available G B v) (f : State G → ℝ) :
    step (siteKernel G u v) f B =
      (f B + u v * f (insertState G B v ha)) / (1 + u v) := by
  let Y := insertState G B v ha
  have hne : B ∉ ({Y} : Finset (State G)) := by
    intro he
    have he' := Finset.mem_singleton.mp he
    exact ha.1 (he'.symm ▸ (show v ∈ Y.val from Finset.mem_insert_self _ _))
  have hshape : siteFiber G v B = {B, Y} := by rw [siteFiber_shape G v B ha.1, dif_pos ha]
  have hB := hardCore_pos G u hu B
  have hp : 0 < u v := hu v
  rw [site_step_eq, hshape]
  simp only [Finset.sum_insert hne, Finset.sum_singleton]
  rw [show hardCore G u Y = u v * hardCore G u B from hardCore_insert G u B v ha]
  field_simp
  ring

/-- Expanded birth and death rates of one term in the generator. -/
theorem site_generator_rates (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (f : State G → ℝ) (X : State G) (v : V) :
    (1 + u v) * (f X - step (siteKernel G u v) f X) =
      if v ∈ X.val then f X - f (eraseState G X v) else
        if ha : Available G X v then u v * (f X - f (insertState G X v ha)) else 0 := by
  have hd : 1 + u v ≠ 0 := by have := hu v; positivity
  by_cases hv : v ∈ X.val
  · let B := eraseState G X v
    have ha : Available G B v := by
      refine ⟨by simp [B, eraseState], ?_⟩
      change G.IsIndepSet (↑(insert v (X.val.erase v)) : Set V)
      rw [Finset.insert_erase hv]
      exact X.property
    have he : insertState G B v ha = X := Subtype.ext (Finset.insert_erase hv)
    have hfib : step (siteKernel G u v) f X = step (siteKernel G u v) f B := by
      simp only [site_step_eq, B, siteFiber_erase]
    rw [if_pos hv, hfib, site_step_pair G u hu v B ha, he]
    change (1 + u v) * (f X - (f B + u v * f X) / (1 + u v)) = f X - f B
    field_simp
    ring
  · rw [if_neg hv]
    by_cases ha : Available G X v
    · rw [dif_pos ha, site_step_pair G u hu v X ha]
      field_simp
      ring
    · have hshape : siteFiber G v X = {X} := by rw [siteFiber_shape G v X hv, dif_neg ha]
      have hX := hardCore_pos G u hu X
      simp only [dif_neg ha, site_step_eq, hshape, Finset.sum_singleton,
        mul_comm (hardCore G u X), mul_div_cancel_right₀ _ hX.ne', sub_self, mul_zero]

/-- Expanded birth and death rates of the generator used in the energy estimate. -/
theorem negativeGenerator_rates (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (f : State G → ℝ) (X : State G) :
    negativeGenerator G u f X =
      ∑ v, if v ∈ X.val then f X - f (eraseState G X v) else
        if ha : Available G X v then u v * (f X - f (insertState G X v ha)) else 0 :=
  Finset.sum_congr rfl fun v _ => site_generator_rates G u hu f X v

def birthBilinear (u : V → ℝ) (f g : State G → ℝ) : ℝ :=
  ∑ X, hardCore G u X * ∑ v, if h : Available G X v then
    u v * ((f (insertState G X v h) - f X) * (g (insertState G X v h) - g X))
    else 0

theorem generator_integration_by_parts (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (f g : State G → ℝ) :
    mean (hardCore G u) (fun X => f X * negativeGenerator G u g X) =
      birthBilinear G u f g := by
  unfold mean negativeGenerator birthBilinear
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (State G)))]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hv : 1 + u v ≠ 0 := by have := hu v; positivity
  calc
    _ = (1 + u v) * mean (hardCore G u)
        (fun X => f X * (g X - step (siteKernel G u v) g X)) := by
      simp only [mean, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ => by ring
    _ = _ := by rw [site_birth_bilinear G u hu v f g, ← mul_div_assoc, mul_div_cancel_left₀ _ hv]

theorem generator_diagonal (u : V → ℝ) (hu : ∀ v, 0 < u v) (f : State G → ℝ) :
    mean (hardCore G u) (fun X => f X * negativeGenerator G u f X) =
      birthEnergy G u f := by
  rw [generator_integration_by_parts G u hu]
  simp only [birthBilinear, birthEnergy, pow_two]

theorem generator_symmetric (u : V → ℝ) (hu : ∀ v, 0 < u v) (f g : State G → ℝ) :
    mean (hardCore G u) (fun X => f X * negativeGenerator G u g X) =
      mean (hardCore G u) (fun X => g X * negativeGenerator G u f X) := by
  rw [generator_integration_by_parts G u hu, generator_integration_by_parts G u hu]
  simp only [birthBilinear, mul_comm (f _ - f _) (g _ - g _)]

/-- The deterministic lower bound needed from the total second-difference energy. -/
def GeneratorEstimate (u : V → ℝ) : Prop :=
  ∀ f, birthEnergy G u f ≤ 2 * normSq (hardCore G u) (negativeGenerator G u f)

theorem generator_positive_eigenvalue (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (henergy : GeneratorEstimate G u) (f : State G → ℝ) (hf : f ≠ 0)
    (γ : ℝ) (hγ : 0 < γ) (hEigen : ∀ X, negativeGenerator G u f X = γ * f X) :
    1 / 2 ≤ γ := by
  let μ := hardCore G u
  obtain ⟨X, hX⟩ : ∃ X, f X ≠ 0 := by
    by_contra! hn
    exact hf (funext hn)
  have hpos : 0 < normSq μ f := by
    have h := mul_pos (hardCore_pos G u hu X) (sq_pos_of_ne_zero hX)
    exact h.trans_le (Finset.single_le_sum (f := fun Y => μ Y * (f Y)^2)
      (fun Y _ => mul_nonneg (hardCore_pos G u hu Y).le (sq_nonneg _)) (Finset.mem_univ X))
  have hdiag : birthEnergy G u f = γ * normSq μ f := by
    rw [← generator_diagonal G u hu f]
    simp only [normSq, mean, hEigen, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  have hs : normSq μ (negativeGenerator G u f) = γ^2 * normSq μ f := by
    simp only [normSq, mean, hEigen, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  have h := henergy f
  change birthEnergy G u f ≤ 2 * normSq μ _ at h
  rw [hdiag, hs] at h
  have h' : γ * normSq μ f ≤ (2 * γ) * (γ * normSq μ f) := by
    convert h using 1
    ring
  exact (le_mul_iff_one_le_left (mul_pos hγ hpos)).mp h' |> fun hh => by linarith

theorem birthEnergy_nonneg (u : V → ℝ) (hu : ∀ v, 0 < u v) (f : State G → ℝ) :
    0 ≤ birthEnergy G u f := by
  exact Finset.sum_nonneg fun X _ =>
    mul_nonneg (hardCore_pos G u hu X).le <| Finset.sum_nonneg fun v _ => by
      split
      · exact mul_nonneg (hu v).le (sq_nonneg _)
      · rfl

theorem birthEnergy_eq_zero_constant (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (f : State G → ℝ) (hzero : birthEnergy G u f = 0) :
    f = fun _ => f (emptyState G) := by
  let D (X : State G) (v : V) : ℝ := if h : Available G X v then
    u v * (f (insertState G X v h) - f X)^2 else 0
  have hD (X : State G) (v : V) : 0 ≤ D X v := by
    unfold D
    split
    · exact mul_nonneg (hu v).le (sq_nonneg _)
    · rfl
  have hedge (X : State G) (v : V) (hv : Available G X v) :
      f (insertState G X v hv) = f X := by
    have h1 := Finset.single_le_sum (f := D X) (fun w _ => hD X w) (Finset.mem_univ v)
    have h2 := Finset.single_le_sum (f := fun Y => hardCore G u Y * ∑ w, D Y w)
      (fun Y _ => mul_nonneg (hardCore_pos G u hu Y).le (Finset.sum_nonneg fun w _ => hD Y w))
      (Finset.mem_univ X)
    have hh := (mul_le_mul_of_nonneg_left h1 (hardCore_pos G u hu X).le).trans h2
    change hardCore G u X * D X v ≤ birthEnergy G u f at hh
    by_contra hne
    have hpos : 0 < D X v := by
      rw [show D X v = u v * (f (insertState G X v hv) - f X)^2 by simp [D, hv]]
      exact mul_pos (hu v) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    exact (not_lt_of_ge (hzero ▸ hh)) (mul_pos (hardCore_pos G u hu X) hpos)
  funext X
  change f X = f (emptyState G)
  generalize hk : X.val.card = k
  induction k using Nat.strong_induction_on generalizing X with
  | h k ih =>
    by_cases hX : X.val.Nonempty
    · obtain ⟨v, hv⟩ := hX
      let Y := eraseState G X v
      have ha : Available G Y v := by
        refine ⟨by simp [Y, eraseState], ?_⟩
        change G.IsIndepSet (↑(insert v (X.val.erase v)) : Set V)
        rw [Finset.insert_erase hv]
        exact X.property
      have he : insertState G Y v ha = X := Subtype.ext (Finset.insert_erase hv)
      have hlt : Y.val.card < k := by
        rw [← hk]
        exact Finset.card_erase_lt_of_mem hv
      rw [← he, hedge]
      exact ih _ hlt Y rfl
    · have he : X = emptyState G := Subtype.ext (Finset.not_nonempty_iff_eq_empty.mp hX)
      rw [he]

theorem negativeGenerator_kernel_constant (u : V → ℝ) (hu : ∀ v, 0 < u v)
    (f : State G → ℝ) (hf : negativeGenerator G u f = 0) :
    f = fun _ => f (emptyState G) := by
  apply birthEnergy_eq_zero_constant G u hu
  rw [← generator_diagonal G u hu, hf]
  simp [mean]

end
end P8Hardcore
