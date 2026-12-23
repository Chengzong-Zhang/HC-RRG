import Transition.SmallActivityGreenAdjacent
import Transition.SmallActivityGreenCov
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

theorem perturbed_bound {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hs : Signs G σ)
    {C γ η : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    (hη : 0 ≤ η) (hsmall : η*(2*d) ≤ γ/2)
    (a : V → ℝ) (g : Field G) (hg : Legal G g) (hp : ∀ i X, 0 ≤ g i X)
    (he : ∀ i X, Available G X i → op G u g i X ≤
      a i + η * ∑ j, if G.Adj i j then u j * g j X else 0) :
    γ * pairing G u a g ≤ 4 * ∑ i, a i^2 := by
  have hn : 0 ≤ E G u g := sum_nonneg fun i _ => sum_nonneg fun X _ =>
    mul_nonneg (hardCore_pos G u hu X).le (mul_nonneg (hu i).le (sq_nonneg _))
  have hb : γ * E G u g ≤ pairing G u a g + η * (2*d * E G u g) := by
    refine (op_bound G u σ hu hs h g hg).trans (le_trans ?_
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (adjacency_energy G u hd hu hu' g) hη)))
    unfold pairing
    simp only [mul_sum _ _ η,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun X _ => ?_
    by_cases hi : Available G X i
    · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (he i X hi) (hp i X)) (hu i).le)
          (hardCore_pos G u hu X).le) ?_
      exact le_of_eq (by ring)
    simp [hg i X hi]
  have hm : γ/2 * E G u g ≤ pairing G u a g := by
    linarith only [hb,mul_le_mul_of_nonneg_right hsmall hn]
  linarith only [mul_le_mul_of_nonneg_left hm hγ.le,pairing_young G u hu hu' a g hγ]

theorem weighted {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hs : Signs G σ)
    {C γ η : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    (hη : 0 ≤ η) (hsmall : η*(2*d) ≤ γ/2)
    (w : V → V → ℝ) (hp : ∀ i z, 0 ≤ w i z)
    (hw : ∀ i, w i i = 1)
    (hw' : ∀ i j z, G.Adj i j → w i z ≤ (1+η)*w j z)
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    γ * (∑ i, ∑ z, a i * a z * (w i z * M G u σ hu i z)) ≤ 4 * ∑ i, a i^2 := by
  let b : V → V → ℝ := fun i z => w i z * a z
  let R := kernel G u σ hu
  let g := blend G b R
  have hr (z i X) : 0 ≤ R z i X := kernel_pos G u σ hu hs hγ h _ _ _
  have hg : Legal G g := legal_blend G b R (fun _ => legal_response G u σ hu _)
  have hg' (i X) : 0 ≤ g i X := sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hp i z) (ha z)) (hr z i X)
  have he (i X) (hi : Available G X i) : op G u g i X ≤
      a i + η * ∑ j, if G.Adj i j then u j * g j X else 0 := by
    rw [show g = blend G b (kernel G u σ hu) from rfl,
      op_kernel_blend G u σ hu hs b i X hi,show b i i = a i by simp [b,hw],mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    by_cases hij : G.Adj i j
    · rw [if_pos hij,if_pos hij,mul_left_comm η]
      apply mul_le_mul_of_nonneg_left _ (hu j).le
      rw [blend,mul_sum]
      refine sum_le_sum fun z _ => ?_
      have hh : b i z - b j z ≤ η*b j z := by
        unfold b
        linarith only [mul_le_mul_of_nonneg_right (hw' i j z hij) (ha z)]
      rw [← mul_assoc η]
      exact mul_le_mul_of_nonneg_right hh (hr z j X)
    simp [hij]
  have heq : (∑ i, ∑ z, a i * a z * (w i z * M G u σ hu i z)) = pairing G u a g := by
    simp only [pairing,g,blend,b,R,M,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun z _ => by ring
  rw [heq]
  exact perturbed_bound G u σ hd hu hu' hs hγ h hη hsmall a g hg hg' he
end
end Transition.Green
#print axioms Transition.Green.weighted