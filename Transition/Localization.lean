import Transition.Forms
namespace Transition
open P8Hardcore
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def times (χ : State G → ℝ) (g : V → State G → ℝ) := fun i X => χ X * g i X

def polar (u : V → ℝ) (g k : V → State G → ℝ) (X : State G) (i j : V) :=
  if i = j then (1+u i)*u i*(g i X*k i X)
  else if G.Adj i j then u i*u j*(g i X*k j X)
  else u i*u j*(birthGradient G (g i) j X * birthGradient G (k i) j X)

def commutator (u : V → ℝ) (g : V → State G → ℝ) (χ : State G → ℝ)
    (X : State G) (i j : V) :=
  if i ≠ j ∧ ¬G.Adj i j then
    if hj : Available G X j then
      u i*u j*g i X*g i (insertState G X j hj)*(birthGradient G χ j X)^2
    else 0
  else 0

/-- §19.1 (lines 3981–3986). Zero extension of a field off legal births is
the application of coord. Identity valid even without the gradient constraint. -/
theorem localization (u : V → ℝ) (g : V → State G → ℝ) (χ : State G → ℝ) :
    fieldSum G u (polar G u (times G χ g) (times G χ g)) -
      fieldSum G u (polar G u g (times G (fun x => (χ x)^2) g)) =
      fieldSum G u (commutator G u g χ) := by
  unfold fieldSum
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun X _ => ?_
  by_cases he : i = j
  · subst j
    simp [polar,commutator,times]
    ring
  by_cases ha : G.Adj i j
  · simp [polar,commutator,times,he,ha]
    ring
  by_cases hj : Available G X j
  · simp only [polar,commutator,times,birthGradient,if_neg he,if_neg ha,
      if_pos (And.intro he ha),dif_pos hj]
    ring
  · simp [polar,commutator,times,birthGradient,he,ha,hj]

theorem coord_energy (u : V → ℝ) (F : V → State G → ℝ) :
    fieldSum G u (polar G u (coord G F) (coord G F)) = fieldSum G u (interaction G u F) := by
  unfold fieldSum
  simp only [polar,interaction,dif,pow_two]

theorem arbitrary_nonneg (u : V → ℝ) (hu : ∀ i, 0 < u i) (F : V → State G → ℝ) :
    0 ≤ fieldSum G u (interaction G u F) := by
  rw [hodge G u hu]
  apply add_nonneg
  · exact Finset.sum_nonneg fun X _ =>
      mul_nonneg (hardCore_pos G u hu X).le (sq_nonneg _)
  · unfold fieldSum
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le ?_
    unfold curlTerm
    split
    · have := hu i
      have := hu j
      positivity
    · exact le_rfl
end
end Transition
