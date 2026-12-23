import Transition.SmallActivityLemma91
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

def flip (g : Field G) : Field G := fun i X => σ i * g i X

def row (g : Field G) (i j : V) (X : State G) :=
  if i = j then (1+u i)*g i X
  else if G.Adj i j then -(u j*g j X)
  else siteRate G u (g i) j X

def op (g : Field G) : Field G := fun i X => ∑ j, row G u g i j X

omit [Fintype V] in
theorem rate_linear (a b : ℝ) (f h : State G → ℝ) (j : V) (X : State G) :
    siteRate G u (fun Y => a*f Y+b*h Y) j X =
      a*siteRate G u f j X+b*siteRate G u h j X := by
  unfold siteRate birthGradient
  split_ifs <;> ring

theorem op_linear (a b : ℝ) (g k : Field G) (i : V) (X : State G) :
    op G u (fun j Y => a*g j Y+b*k j Y) i X =
      a*op G u g i X+b*op G u k i X := by
  unfold op
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold row
  split_ifs
  · ring
  · ring
  exact rate_linear G u _ _ _ _ j X

theorem site_sum (hu : ∀ i, 0 < u i) (f : State G → ℝ) (X : State G) :
    negativeGenerator G u f X = ∑ i, siteRate G u f i X := by
  rw [negativeGenerator_rates G u hu]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ X.val
  · simp [siteRate,hj]
  by_cases h : Available G X j
  · simp only [siteRate,hj,if_false,birthGradient,dif_pos h]
    ring
  simp [siteRate,hj,birthGradient,h]

theorem op_gradient (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    (h f : State G → ℝ) (c : ℝ) (he : ∀ X, negativeGenerator G u h X = f X - c)
    (i : V) (X : State G) (hi : Available G X i) :
    op G u (flip G σ (birthGradient G h)) i X = σ i * birthGradient G f i X := by
  let Y := insertState G X i hi
  have hy : birthGradient G f i X = negativeGenerator G u h Y - negativeGenerator G u h X := by
    rw [he,he,sub_sub_sub_cancel_right]
    exact dif_pos hi
  rw [hy,site_sum G u hu,site_sum G u hu,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show Y = insertState G X i hi by rfl,siteRate_insert_difference G u h X i j hi]
  unfold row flip
  by_cases hij : i = j
  · simp only [if_pos hij];ring
  rw [if_neg hij,if_neg hij]
  by_cases ha : G.Adj i j
  · rw [if_pos ha,if_pos ha]
    have hsign : σ j = -σ i := by
      have hh := congrArg (σ i * ·) (hs.2 i j ha)
      dsimp only at hh
      rw [← mul_assoc,← sq,hs.1,one_mul,mul_neg_one] at hh
      exact hh
    rw [hsign]
    ring
  rw [if_neg ha,if_neg ha]
  simpa only [zero_mul,add_zero] using rate_linear G u (σ i) 0 (birthGradient G h i) h j X

theorem op_pair (hu : ∀ i, 0 < u i) (hs : Signs G σ) (g k : Field G) :
    (∑ i, ∑ X, hardCore G u X * (u i * (g i X * op G u k i X))) =
      fieldSum G u (polar G u (flip G σ g) (flip G σ k)) := by
  unfold fieldSum op
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j
    refine sum_congr rfl fun X _ => ?_
    simp only [row,polar,flip,if_true,mul_mul_mul_comm (σ i) _ (σ i),← sq,hs.1]
    ring
  by_cases ha : G.Adj i j
  · refine sum_congr rfl fun X _ => ?_
    simp only [row,polar,flip,if_neg he,if_pos ha,mul_mul_mul_comm (σ i) _ (σ j),hs.2 i j ha]
    ring
  have h := congrArg (u i * ·) (site_dual G u hu (k i) (g i) j)
  dsimp only at h
  rw [mul_sum,mul_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun X _ => ?_
    simp only [row,if_neg he,if_neg ha]
    ring
  refine sum_congr rfl fun X _ => ?_
  simp only [polar,flip,if_neg he,if_neg ha]
  by_cases hj : Available G X j
  · simp only [birthGradient,flip,dif_pos hj,← mul_sub,mul_mul_mul_comm (σ i) _ (σ i),← sq,hs.1]
    ring
  simp [birthGradient,hj]
end
end Transition.Green
#print axioms Transition.Green.op_gradient
#print axioms Transition.Green.op_pair