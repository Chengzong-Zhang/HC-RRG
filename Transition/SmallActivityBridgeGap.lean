import Transition.SmallActivityBridgeCuts
import Transition.SmallActivityPoincare
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 400000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}

section
variable {V : Type} [Fintype V] (J : SimpleGraph V) (u : V → ℝ)
theorem K_gradient (hu : ∀ i, 0 < u i) (w : State J → ℝ) :
    K J u (birthGradient J w) = normSq (hardCore J u) (lap J u w) := by
  have h0 : coord J 0 = 0 := by
    funext i X
    by_cases h : Available J X i <;> simp [coord,birthGradient,h]
  have h1 : K J u 0 = 0 := by
    simpa using scale_K J u 0 0
  have h2 : vary J 0 w 1 = fun _ => w := by funext i X;simp [vary]
  have h3 := K_vary J u hu 0 w 1
  rw [h0,h1,h2,show divField J u 0 = 0 from lap_zero J u] at h3
  simp only [Pi.zero_apply,zero_mul,mean,sum_const_zero,zero_add,one_pow,one_mul,mul_zero] at h3
  exact h3

theorem scalar_of_K (hu : ∀ i, 0 < u i) {c : ℝ} (hc : 0 < c)
    (h : ∀ g, Legal J g → c * E J u g ≤ K J u g) :
    ∀ f, c * variance (hardCore J u) f ≤ birthEnergy J u f := by
  intro f
  let μ := hardCore J u
  let p := fun X => f X - mean μ f
  have hp : mean (hardCore J u) p = 0 := by
    simp only [p,mean,mul_sub,sum_sub_distrib,← sum_mul,hardCore_sum J u (fun i => (hu i).le),
      one_mul,μ,sub_self]
  obtain ⟨w,hw⟩ := lap_solve J u hu p hp
  have hK := h (birthGradient J w) (legal_coord J (fun _ => w))
  rw [K_gradient J u hu,hw,E_gradient] at hK
  have h1 : 0 ≤ E J u (coord J (vary J (fun _ => w) p (-c⁻¹))) :=
    sum_nonneg fun i _ => sum_nonneg fun X _ => mul_nonneg (hardCore_pos J u hu X).le
      (mul_nonneg (hu i).le (sq_nonneg _))
  rw [E_vary J u hu,show divField J u (fun _ => w) = p from hw] at h1
  change 0 ≤ E J u (birthGradient J w) + 2*(-c⁻¹)*mean μ (fun X => p X*p X) +
    (-c⁻¹)^2*birthEnergy J u p at h1
  rw [E_gradient,show mean μ (fun X => p X*p X) = normSq μ p by simp [normSq,sq],
    show birthEnergy J u p = birthEnergy J u f by simp only [p,birthEnergy,sub_sub_sub_cancel_right]]
    at h1
  have h2 := mul_nonneg (sq_nonneg c) h1
  have hid (a b d : ℝ) :
      c^2*(a + 2*(-c⁻¹)*b + (-c⁻¹)^2*d) = c^2*a-2*c*b+d := by
    field_simp
    ring
  rw [hid] at h2
  change c * normSq μ p ≤ birthEnergy J u f
  change c * birthEnergy J u w ≤ normSq μ p at hK
  linarith only [h2,mul_le_mul_of_nonneg_left hK hc.le]
end

attribute [local instance high] Small.stateFintype
theorem gap_of_K {m : ℕ} (J : Graph m) [Nonempty (Fin m)] {z c : ℝ} (hz : 0 < z)
    (hz' : z ≤ 1.05) (hc : 0 < c)
    (h : ∀ g, Legal J g → c * E J (fun _ => z) g ≤ K J (fun _ => z) g) :
    c/((1+1.05)*m) ≤ gap J z := by
  have hm : (0:ℝ) < m := by simpa using (Nat.cast_pos (α:=ℝ)).mpr (Fintype.card_pos (α:=Fin m))
  rw [Small.gap_bridge]
  refine gap_of_poincare ⟨_,Small.bit_var_pos J hz (Classical.arbitrary _)⟩ ?_
  intro f
  rw [dirichlet_heatBath J z hz,Fintype.card_fin,div_mul_eq_mul_div]
  exact div_le_div₀ (birthEnergy_nonneg J _ (fun _ => hz) f)
    (scalar_of_K J _ (fun _ => hz) hc h f) (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_left hz' hm.le])
end
end Transition.Bridge

#print axioms Transition.Bridge.gap_of_K