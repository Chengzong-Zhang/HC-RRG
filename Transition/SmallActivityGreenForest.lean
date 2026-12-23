import Transition.SmallActivityGreenWeight
import Transition.SmallActivityGreenDistance
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

variable {W : Type} (A : SimpleGraph W) (e : V → W)

def tail (k : ℕ) (m : V → V → ℝ) (i j : V) := if Far A k (e i) (e j) then m i j else 0

omit [Fintype V] in
theorem tail_symm (k : ℕ) (m : V → V → ℝ) (hs : ∀ i j, m i j = m j i) (i j : V) :
    tail A e k m i j = tail A e k m j i := by
  simp only [tail,show Far A k (e i) (e j) ↔ Far A k (e j) (e i) from
    ⟨far_symm A k,far_symm A k⟩,hs i j]

omit [Fintype V] in
theorem tail_pos (k : ℕ) (m : V → V → ℝ) (hp : ∀ i j, 0 ≤ m i j) (i j : V) :
    0 ≤ tail A e k m i j := by
  unfold tail
  split
  · exact hp i j
  exact le_rfl

theorem tail_bound {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hs : Signs G σ)
    {C γ η : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    (hη : 0 ≤ η) (hsmall : η*(2*d) ≤ γ/2)
    (he : ∀ i j, G.Adj i j → A.Adj (e i) (e j)) (k : ℕ) :
    bounded (tail A e k (M G u σ hu)) (4/γ * ((1+η)⁻¹)^k) := by
  let w (i z : V) := expWeight A k η (e i) (e z)
  have hp (i z : V) : 0 ≤ w i z := by unfold w expWeight; positivity
  have hw (i : V) : w i i = 1 := by simp [w,expWeight,cutoff_self]
  have hw' (i j z : V) (hij : G.Adj i j) : w i z ≤ (1+η)*w j z :=
    expWeight_adj A k hη _ _ _ (he i j hij)
  intro a ha
  have hb := weighted G u σ hd hu hu' hs hγ h hη hsmall w hp hw hw' a ha
  have hp' := M_nonneg G u σ hu hs hγ h
  have ht : (1+η)^k * bil (tail A e k (M G u σ hu)) a a ≤
      ∑ i, ∑ z, a i * a z * (w i z * M G u σ hu i z) := by
    simp only [bil,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun z _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha i) (ha z))
    by_cases hx : Far A k (e i) (e z)
    · simp [tail,hx,w,expWeight,cutoff_far A k _ _ hx]
    rw [tail,if_neg hx,mul_zero]
    exact mul_nonneg (hp i z) (hp' i z)
  have hm := (mul_le_mul_of_nonneg_left ht hγ.le).trans hb
  apply le_of_mul_le_mul_left _ (mul_pos hγ (by positivity : (0:ℝ) < (1+η)^k))
  rw [mul_assoc γ]
  refine hm.trans_eq ?_
  have hn : 0 < 1+η := by positivity
  rw [inv_pow]
  field_simp

def LocalCovariance (c θ : ℝ) (m : V → V → ℝ) :=
  (∀ i j, 0 ≤ m i j) ∧ (∀ i j, m i j = m j i) ∧
  (∀ a b : V → ℝ, ∀ f g : State G → ℝ, control G a f → control G b g →
    |cov G u f g| ≤ bil m a b) ∧
  (∀ k : ℕ, ∀ a : V → ℝ,
    (∑ i, (∑ j, tail A e k m i j * a j)^2) ≤ (c*θ^k)^2 * ∑ i, a i^2)

theorem forest_covariance {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hf : G.IsAcyclic)
    {C γ η : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    (hη : 0 ≤ η) (hsmall : η*(2*d) ≤ γ/2)
    (he : ∀ i j, G.Adj i j → A.Adj (e i) (e j)) :
    ∃ m : V → V → ℝ, LocalCovariance G u A e (8/γ) ((1+η)⁻¹) m := by
  obtain ⟨s,hs⟩ := forest_signs G hf
  let m := M G u s hu
  have hp := M_nonneg G u s hu hs hγ h
  have hm := M_symm G u s hu hs
  refine ⟨m,hp,hm,fun _ _ _ _ hf hg => cov_bound G u s hu hs hγ h hf hg,?_⟩
  intro k a
  have ha := tail_bound G u s A e hd hu hu' hs hγ h hη hsmall he k
  have hb := matrix_norm _ (tail_pos A e k m hp) (tail_symm A e k m hm) (by positivity) ha a
  rw [show 2*(4/γ*((1+η)⁻¹)^k) = 8/γ*((1+η)⁻¹)^k by ring] at hb
  exact hb
end
end Transition.Green
#print axioms Transition.Green.forest_covariance