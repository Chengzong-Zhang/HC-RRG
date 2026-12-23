import Transition.GeometryAsymptotic
import Transition.TurnOrder
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

def sigmaSlope (d : ℕ) (s σ b x : ℝ) := slope d s x b + (1-σ)*x

structure SigmaCenter (d : ℕ) (s σ b a : ℝ) : Prop where
  hd : 0 < d
  hl : 100000000 ≤ L d
  hs : Scale d s
  hσ : σ ∈ Icc (0:ℝ) 1
  hb : b ∈ Ioo (0:ℝ) (Real.log 1.05)
  ha : a ∈ Icc (1/L d) (4/L d)
  hz : sigmaSlope d s σ b a = 0
  hx : slopeX s a b + (1-σ) = 0

variable {d : ℕ} {s σ b a x : ℝ}

theorem sigma_deriv (d : ℕ) (s σ b : ℝ) (hx : 0 < x) :
    HasDerivAt (sigmaSlope d s σ b) (slopeX s x b + (1-σ)) x := by
  simpa [sigmaSlope] using (slope_x_deriv d s b hx).add ((hasDerivAt_id' x).const_mul (1-σ))

theorem sigma_center (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hσ : σ ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) (Real.log 1.05))
    (hm : ∀ x ∈ Icc (1/L d) (4/L d), 0 ≤ sigmaSlope d s σ b x)
    (ha : a ∈ Icc (1/L d) (4/L d)) (hz : sigmaSlope d s σ b a = 0) :
    SigmaCenter d s σ b a := by
  have hp : 0 < L d := by linarith
  obtain ⟨hlo,hhi,_⟩ := scale_sandwich hd hl hs
  have h0 : 0 < 1/L d := by positivity
  have h4 : 4/L d < 0.09 := (div_lt_iff₀ hp).mpr (by linarith)
  have hu : b ≤ 0.1 := by linarith [hb.2,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have h1 : AntitoneOn (sigmaSlope d s σ b) (Ioc 0 (1/L d)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => slopeX s x b + (1-σ))
      (convex_Ioc _ _)
    · exact fun x hx => (sigma_deriv d s σ b hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (sigma_deriv d s σ b (interior_subset hx).1).hasDerivWithinAt
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := interior_subset hx
    have hi := inv_anti₀ hx₁ hx₂
    rw [inv_div,div_one] at hi
    unfold slopeX
    linarith [mul_le_mul_of_nonneg_left (logisticD_bounds (b-x)).2 hs.1.le,hσ.1]
  have h2 : MonotoneOn (sigmaSlope d s σ b) (Icc (4/L d) 0.09) := by
    intro x hx y hy h
    exact add_le_add (slope_right hl hlo hb.1.le hu hx hy h)
      (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hσ.2))
  have h3 : IsLocalMin (sigmaSlope d s σ b) a := by
    filter_upwards [Ioo_mem_nhds (h0.trans_le ha.1) (ha.2.trans_lt h4)] with x hx
    apply hz.le.trans
    have he := ha.1.trans ha.2
    rcases le_total x (1/L d) with h|h
    · exact (hm _ ⟨le_rfl,he⟩).trans (h1 ⟨hx.1,h⟩ ⟨h0,le_rfl⟩ h)
    rcases le_total x (4/L d) with k|k
    · exact hm x ⟨h,k⟩
    exact (hm _ ⟨he,le_rfl⟩).trans (h2 ⟨le_rfl,h4.le⟩ ⟨k,hx.2.le⟩ k)
  exact ⟨hd,hl,hs,hσ,hb,ha,hz,h3.hasDerivAt_eq_zero (sigma_deriv _ _ _ _ (h0.trans_le ha.1))⟩

theorem sigma_exists (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hb : σ = 1 ∧ Turn d s b ∨ σ = 0 ∧ RelaxTurn d s b) :
    ∃ a, SigmaCenter d s σ b a := by
  rcases hb with ⟨rfl,h1⟩|⟨rfl,h0⟩
  · obtain ⟨a,ha,hz⟩ := h1.2.2.2
    exact ⟨a,sigma_center hd hl hs ⟨by norm_num,le_rfl⟩ ⟨h1.1,h1.2.1⟩
      (by simpa [sigmaSlope] using h1.2.2.1) ha (by simpa [sigmaSlope] using hz)⟩
  · obtain ⟨a,ha,hz⟩ := h0.2.2.2
    exact ⟨a,sigma_center hd hl hs ⟨le_rfl,by norm_num⟩ ⟨h0.1,h0.2.1⟩
      (by simpa [sigmaSlope] using h0.2.2.1) ha (by simpa [sigmaSlope] using hz)⟩

end
end Transition
