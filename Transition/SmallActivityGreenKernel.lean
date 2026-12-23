import Transition.SmallActivityGreenOrder
import Transition.SmallActivityGreenPoisson
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

def blend (w : V → V → ℝ) (r : V → Field G) : Field G := fun i X => ∑ z, w i z * r z i X

def response (hu : ∀ i, 0 < u i) (f : State G → ℝ) :=
  flip G σ (birthGradient G (solution G u hu f))

def coordinate (z : V) (X : State G) := if z ∈ X.val then σ z else 0

def kernel (hu : ∀ i, 0 < u i) (z : V) := response G u σ hu (coordinate G σ z)

theorem legal_response (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    Legal G (response G u σ hu f) :=
  flip_legal G σ (fun _ _ h => dif_neg h)

theorem legal_blend (w : V → V → ℝ) (r : V → Field G) (hr : ∀ z, Legal G (r z)) :
    Legal G (blend G w r) := by
  intro i X hi
  exact sum_eq_zero fun z _ => by rw [hr z i X hi,mul_zero]

theorem response_eq (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    (f : State G → ℝ) (i : V) (X : State G) (hi : Available G X i) :
    op G u (response G u σ hu f) i X = σ i * birthGradient G f i X :=
  op_gradient G u σ hu hs _ _ _ (solution_eq G u hu f) i X hi

theorem kernel_eq (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    (z i : V) (X : State G) (hi : Available G X i) :
    op G u (kernel G u σ hu z) i X = if i = z then 1 else 0 := by
  rw [kernel,response_eq G u σ hu hs _ i X hi,birthGradient,dif_pos hi]
  by_cases he : i = z
  · subst z
    simp [coordinate,insertState,hi.1,← sq,hs.1]
  simp [coordinate,insertState,he,Ne.symm he]

theorem kernel_pos (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    {C γ : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ) (z i : V) (X : State G) :
    0 ≤ kernel G u σ hu z i X := by
  refine comparison G u σ hu hs hγ h (fun _ _ => 0) _ (fun _ _ _ => rfl)
    (legal_response G u σ hu _) ?_ i X
  intro j Y hj
  change op G u (fun _ _ => 0) j Y ≤ op G u (kernel G u σ hu z) j Y
  rw [kernel_eq G u σ hu hs z j Y hj]
  have he : op G u (fun _ _ => 0) j Y = 0 := by
    refine sum_eq_zero fun k _ => ?_
    simp [row,siteRate,birthGradient]
  rw [he]
  split <;> norm_num

theorem rate_sum (a : V → ℝ) (f : V → State G → ℝ) (j : V) (X : State G) :
    siteRate G u (fun Y => ∑ z, a z * f z Y) j X =
      ∑ z, a z * siteRate G u (f z) j X := by
  by_cases hj : j ∈ X.val
  · simp only [siteRate,if_pos hj,mul_sub,sum_sub_distrib]
  by_cases ha : Available G X j
  · simp only [siteRate,if_neg hj,birthGradient,dif_pos ha,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun z _ => by ring
  simp [siteRate,hj,birthGradient,ha]

theorem row_blend (w : V → V → ℝ) (r : V → Field G)
    (i j : V) (X : State G) :
    row G u (blend G w r) i j X =
      (∑ z, w i z * row G u (r z) i j X) +
      if G.Adj i j then u j * ∑ z, (w i z - w j z) * r z j X else 0 := by
  by_cases he : i = j
  · subst j
    simp only [row,blend,if_true,if_neg (G.irrefl),add_zero,mul_sum]
    exact sum_congr rfl fun z _ => by ring
  by_cases ha : G.Adj i j
  · simp only [row,blend,if_neg he,if_pos ha,mul_sum,← sum_neg_distrib,← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  simp only [row,blend,if_neg he,if_neg ha,add_zero]
  exact rate_sum G u (w i) (fun z => r z i) j X

theorem op_kernel_blend (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    (w : V → V → ℝ) (i : V) (X : State G) (hi : Available G X i) :
    op G u (blend G w (kernel G u σ hu)) i X = w i i +
      ∑ j, if G.Adj i j then u j * ∑ z, (w i z - w j z) * kernel G u σ hu z j X else 0 := by
  unfold op
  simp_rw [row_blend]
  rw [sum_add_distrib,sum_comm]
  congr 1
  have hh (z) : (∑ j, row G u (kernel G u σ hu z) i j X) = if i = z then 1 else 0 :=
    kernel_eq G u σ hu hs z i X hi
  simp_rw [← mul_sum,hh]
  simp
end
end Transition.Green
#print axioms Transition.Green.kernel_pos
#print axioms Transition.Green.op_kernel_blend