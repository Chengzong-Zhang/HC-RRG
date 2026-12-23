import Transition.BranchZoomUniform
import Transition.BranchZoomProfile
namespace Transition
noncomputable section
open Classical Real Filter Set
open scoped Topology
set_option maxHeartbeats 1200000

/-- R2 §2, lines 431–441. Both expansions are simultaneous for all
coordinates on each bounded interval. The minimum is selected arbitrarily.
There is no lower bound on the speed at which the excess vanishes. -/
def LocalExpansions : Prop :=
  ∀ S B A V : ℕ → ℝ,
    (∀ᶠ d in atTop, Scale d (S d) ∧ Turn d (S d) (B d) ∧ 0 < V d ∧
      A d ∈ Icc (1/L d) (4/L d) ∧
      ∀ z ∈ Icc (1/L d) (4/L d), slope d (S d) (A d) (B d) ≤ slope d (S d) z (B d)) →
    Tendsto (fun d => L d*V d) atTop (𝓝 0) →
    ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d in atTop, ∀ u : ℝ, |u| ≤ M →
      let x := A d + 2*√(V d / L d)*u
      let b := B d + V d
      0 < x ∧ x ≤ 0.09 ∧
      |2*slope d (S d) x b / (L d*V d) - (u^2-1)| < ε ∧
      |(layerProfile d (S d) 1 x b - layerProfile d (S d) 1 (A d) b) /
        (√(L d) * (V d)^(1.5:ℝ)) - (u^3/3-u)| < ε

theorem local_expansions_proved : LocalExpansions := by
  intro S B A V h hv M hM ε hε
  have hc : ∀ᶠ d in atTop, Critical d (S d) (B d) (A d) := by
    filter_upwards [large_degree,h] with d hd hh
    obtain ⟨hs,hb,_,ha,hmin⟩ := hh
    obtain ⟨z,hz,hz'⟩ := hb.2.2.2
    have he := le_antisymm ((hmin z hz).trans_eq hz') (hb.2.2.1 _ ha)
    obtain ⟨hlo,hhi,_⟩ := scale_sandwich hd.1 hd.2 hs
    exact ⟨hd.1,hd.2,hs,hb,ha,he,turn_stationary hd.2 hlo hhi hb ha he⟩
  have hp := h.mono fun _ h => h.2.2.1
  let δ := ε/(M+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ*M < ε := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hδε : δ ≤ ε := by unfold δ; exact div_le_self hε.le (by linarith)
  filter_upwards [hc,hp,zoom_range hv hc hM,zoom_uniform_slope hv hc hp hM hδ]
    with d hd hd' hxr hs
  intro u hu
  dsimp only
  rw [← zoom_radius_eq hd.pos hd']
  refine ⟨(hxr u hu).1,(hxr u hu).2,?_,?_⟩
  · have he : 2*slope d (S d) (A d+zoom d (V d)*u) (B d+V d)/(L d*V d) - (u^2-1) =
        -(zoomSlope d (S d) (B d) (A d) (V d) u-(1-u^2)) := by
      unfold zoomSlope
      ring
    rw [he,abs_neg]
    exact (hs u hu).trans_le hδε
  exact (nearProfile_bound hd.pos hd' hM hu hδ (fun y hy => (hxr y hy).1) hs).trans_lt hδ'

end
end Transition
#print axioms Transition.local_expansions_proved
