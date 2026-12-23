import Transition.BranchZoomProfile
import Transition.GeometryAsymptotic
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

/-- §2, lines 413–416. The derivative limits hold throughout the critical
scaling regime, even for points that are not roots. -/
theorem zoom_derivative_limits (S X B : ℕ → ℝ)
    (hs : ∀ᶠ d in atTop, Scale d (S d))
    (hx : Tendsto (fun d => L d * X d) atTop (𝓝 2))
    (hb : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun d => deriv (deriv (fun x => slope d (S d) x (B d))) (X d) /
      (L d)^2) atTop (𝓝 (1/4)) ∧
    Tendsto (fun d => deriv (fun b => slope d (S d) (X d) b) (B d) /
      L d) atTop (𝓝 (-1/2)) := by
  have h0 : Tendsto X atTop (𝓝 0) := by
    have hh := geom_inv.mul hx
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [large_degree] with d hd
    rw [← mul_assoc,div_mul_cancel₀ _ (by linarith [hd.2] : L d ≠ 0),one_mul]
  have h1 := (logisticD_cont.tendsto _).comp (hb.sub h0)
  have h2 := (logisticDD_cont.tendsto _).comp (hb.sub h0)
  have ht := scale_limit hs
  constructor
  · have hu := (tendsto_const_nhds (x := (1:ℝ))).div (hx.pow 2) (by norm_num)
    have hw := hu.sub ((ht.mul geom_inv).mul h2)
    rw [show 1/(2:ℝ)^2 - 2*0*logisticDD (0-0) = 1/4 by ring] at hw
    refine hw.congr' ?_
    filter_upwards [large_degree,hx.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))]
      with d hd hpos
    have hp : 0 < L d := by linarith [hd.2]
    have hp' : 0 < X d := pos_of_mul_pos_right hpos hp.le
    have he : deriv (fun x => slope d (S d) x (B d)) =ᶠ[𝓝 (X d)]
        fun x => slopeX (S d) x (B d) := by
      filter_upwards [lt_mem_nhds hp'] with x h
      exact (slope_x_deriv d (S d) (B d) h).deriv
    rw [he.deriv_eq,(slope_xx_deriv _ _ hp').deriv]
    simp only [Function.comp_apply,Pi.div_apply]
    field_simp
    <;> ring
  have hw := geom_inv.sub (ht.mul h1)
  rw [show 0 - 2 * logisticD (0-0) = -1/2 by norm_num [logisticD,h]] at hw
  refine hw.congr (fun d => ?_)
  rw [(slope_b_deriv _ _ _ _).deriv]
  simp only [slopeB,Function.comp_apply]
  ring

theorem zoom_separation (S B V T R : ℕ → ℝ)
    (h : ∀ᶠ d in atTop, Scale d (S d) ∧ Turn d (S d) (B d) ∧ 0 < V d ∧
      ValleyRoots d (S d) (B d+V d) (T d) (R d))
    (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0)) :
    Tendsto (fun d => (R d - T d) / √(V d / L d)) atTop (𝓝 4) := by
  choose! A ha using fun d (hd : 0 < d ∧ 100000000 ≤ L d)
    (hs : Scale d (S d) ∧ Turn d (S d) (B d)) =>
      critical_exists hd.1 hd.2 hs.1 hs.2
  have hc := (large_degree.and h).mono fun d hd => ha d hd.1 ⟨hd.2.1,hd.2.2.1⟩
  have hz := zoom_eventually hc (h.mono fun _ p => p.2.2.1) hv
  obtain ⟨ht,hr⟩ := zoom_sides hv hz (h.mono fun _ p => p.2.2.2)
  have hw := (ht.add hr).const_mul 2
  rw [show (2:ℝ)*(1+1) = 4 by norm_num] at hw
  refine hw.congr' ?_
  filter_upwards [hz] with d hd
  rw [zoom_radius_eq hd.pos hd.hv]
  ring

end
end Transition
#print axioms Transition.zoom_derivative_limits
#print axioms Transition.zoom_separation
