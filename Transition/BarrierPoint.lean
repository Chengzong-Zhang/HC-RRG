import Transition.BarrierExpand
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {V S A B R T : ℕ → ℝ}

theorem zoom_limit (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, ZoomBox d (S d) (B d) (A d) (V d))
    (hr : ∀ᶠ d in atTop, R d ∈ Icc (0:ℝ) 1)
    (ht : ∀ᶠ d in atTop, T d ∈ Icc (0:ℝ) 1) (y : ℝ) :
    Tendsto (fun d => expanded d (S d) (B d) (A d) (V d) y (R d) (T d))
      atTop (𝓝 (1-y^2)) := by
  have hp := hc.mono fun _ h => h.toCritical
  have hs := scale_limit (hp.mono fun _ h => h.hs)
  have hb := turn_limit (hp.mono fun _ h => ⟨h.hs,h.hb⟩)
  have ha := critical_zero hp
  have hf : Tendsto (fun d => L d * (zoom d (V d)*y)) atTop (𝓝 0) := by
    simpa only [mul_assoc,zero_mul] using (zoom_small hv).mul_const y
  have hd := geom_down hf
  have hu := (hb.add (geom_bounded_mul ht (geom_down hv))).sub (ha.add hd)
  have hw := hb.sub (ha.add (geom_bounded_mul hr hd))
  have h1 := (logisticD_cont.tendsto _).comp hu
  have h2 := (logisticDD_cont.tendsto _).comp hw
  have h3 : Tendsto (fun d => L d*(A d+R d*(zoom d (V d)*y))) atTop (𝓝 2) := by
    have hm := (critical_center hp).add (geom_bounded_mul hr hf)
    rw [add_zero] at hm
    refine hm.congr (fun d => ?_)
    ring
  have h4 := (tendsto_const_nhds (x := (1:ℝ))).div (h3.pow 2) (by norm_num)
  have hl := (((hs.mul h1).sub geom_inv).const_mul 2).sub
    ((h4.sub ((hs.mul geom_inv).mul h2)).const_mul (4*y^2))
  have he : 2*(2*logisticD (0+0-(0+0))-0) -
    4*y^2*(1/2^2 - 2*0*logisticDD (0-(0+0))) = 1-y^2 := by
    norm_num [logisticD,h]
    <;> ring
  rw [he] at hl
  exact hl

theorem zoom_point_limit (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, ZoomBox d (S d) (B d) (A d) (V d))
    {y : ℝ} (hy : y ∈ Icc (-4:ℝ) 4) :
    Tendsto (fun d => zoomSlope d (S d) (B d) (A d) (V d) y) atTop (𝓝 (1-y^2)) := by
  choose! r t h using fun d (h : ZoomBox d (S d) (B d) (A d) (V d)) => zoom_expand h hy
  have he := hc.mono fun d hd => h d hd
  exact (zoom_limit hv hc (he.mono fun _ p => p.1) (he.mono fun _ p => p.2.1) y).congr'
    (he.mono fun _ p => p.2.2.symm)

end
end Transition
