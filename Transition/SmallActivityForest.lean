import Transition.SmallActivityVariation
import Transition.SmallActivityMinimum
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 500000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

/-- The minimum one-form quotient for a bipartite graph cannot
lie below its scalar Poincaré constant. Arbitrary positive fields. -/
theorem bipartite_coercive (hu : ∀ i, 0 < u i) {σ : V → ℝ} (hs : Signs G σ)
    {γ : ℝ} (hp : ∀ f, γ * variance (hardCore G u) f ≤ birthEnergy G u f)
    (g : Field G) (hg : Legal G g) : γ * E G u g ≤ K G u g := by
  by_cases he : g = 0
  · rw [he,show (0 : Field G) = (0:ℝ) • g by rw [zero_smul],scale_E,scale_K]
    norm_num
  obtain ⟨r,k,hk,hne,hkr,hmin⟩ := attained G u hu hg he
  let F := liftField G (gauge G σ k)
  let f := divField G u F
  have hF : coord G F = gauge G σ k := recover G (gauge_legal G hk σ)
  have hbest : K G u (coord G F) = r * E G u (coord G F) := by
    refine le_antisymm ?_ (hmin _ (legal_coord G F))
    rw [hF,gauge_E G hs,← hkr]
    exact gauge_K G hs u hu k
  have hstat := gradient_equation G u hu F r hbest hmin
  have h0 : mean (hardCore G u) f = 0 := mean_div_zero G u hu F
  have hf : f ≠ 0 := positive_div G u hu hs hk hne
  obtain ⟨X,hX⟩ : ∃ X, f X ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  have hm : 0 < normSq (hardCore G u) f :=
    (mul_pos (hardCore_pos G u hu X) (sq_pos_of_ne_zero hX)).trans_le
      (single_le_sum (f:=fun Y => hardCore G u Y * f Y ^ 2)
        (fun Y _ => mul_nonneg (hardCore_pos G u hu Y).le (sq_nonneg _)) (mem_univ X))
  have hv : variance (hardCore G u) f = normSq (hardCore G u) f := by
    simp only [variance,h0,sub_zero,normSq]
  have hl := hp f
  rw [hv] at hl
  have hr : γ ≤ r := le_of_mul_le_mul_right (hl.trans_eq hstat) hm
  exact (mul_le_mul_of_nonneg_right hr (E_pos G u hu he).le).trans (hmin _ hg)

/-- Section 9, forest part of the variational argument. -/
theorem forest_coercive (hu : ∀ i, 0 < u i) (ha : G.IsAcyclic)
    {γ : ℝ} (hp : ∀ f, γ * variance (hardCore G u) f ≤ birthEnergy G u f)
    (g : Field G) (hg : Legal G g) : γ * E G u g ≤ K G u g := by
  obtain ⟨_,hs⟩ := forest_signs G ha
  exact bipartite_coercive G u hu hs hp g hg

end
end Transition.Local

#print axioms Transition.Local.forest_coercive
