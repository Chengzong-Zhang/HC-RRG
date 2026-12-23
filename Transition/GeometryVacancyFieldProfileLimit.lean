import Transition.GeometryDiff
import Mathlib.Topology.Sequences
namespace Transition.Field
noncomputable section
open Real Set Filter Classical
open scoped Topology
variable {d : ℕ} {s b δ m : ℝ}

def HasProfile (d : ℕ) (s b m δ : ℝ) :=
  ∃ x ∈ Ioc (0:ℝ) 0.15, -0.1 ≤ b-x ∧ slope d s x b ≤ δ ∧ |m-(L d+b-log x)| ≤ δ

theorem profile_closed {M ε : ℕ → ℝ}
    (hm : Tendsto M atTop (𝓝 m)) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ k in atTop, ∃ x ∈ Ioc (0:ℝ) 0.15, -0.1 ≤ b-x ∧
      slope d s x b ≤ δ ∧ |M k-(L d+b-log x)| ≤ δ+ε k) :
    HasProfile d s b m δ := by
  let a := exp (L d+b-m-δ-2)
  have ha : 0 < a := exp_pos _
  have h₁ : ∀ᶠ k in atTop, ∃ x ∈ Icc a 0.15, -0.1 ≤ b-x ∧
      slope d s x b ≤ δ ∧ |M k-(L d+b-log x)| ≤ δ+ε k := by
    filter_upwards [hp,hm.eventually (gt_mem_nhds (by linarith : m < m+1)),
      he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k h hM hε
    obtain ⟨x,hx,h₁,h₂,h₃⟩ := h
    refine ⟨x,⟨(le_log_iff_exp_le hx.1).mp ?_,hx.2⟩,h₁,h₂,h₃⟩
    linarith only [hM,hε,(abs_le.mp h₃).1]
  obtain ⟨r,hr⟩ := eventually_atTop.mp h₁
  choose X hX using fun k : ℕ => hr (k+r) (Nat.le_add_left _ _)
  obtain ⟨x,hx,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun k => (hX k).1)
  have h₀ := ha.trans_le hx.1
  have hg : Tendsto (fun k => φ k+r) atTop atTop :=
    (tendsto_add_atTop_nat r).comp hφ.tendsto_atTop
  have hh : Tendsto (fun k => slope d s (X (φ k)) b) atTop (𝓝 (slope d s x b)) :=
    (slope_x_deriv d s b h₀).continuousAt.tendsto.comp ht
  have hlog : Tendsto (fun k => log (X (φ k))) atTop (𝓝 (log x)) :=
    (Real.continuousAt_log h₀.ne').tendsto.comp ht
  have hsub : Tendsto (fun k => b-X (φ k)) atTop (𝓝 (b-x)) :=
    tendsto_const_nhds.sub ht
  refine ⟨x,⟨h₀,hx.2⟩,ge_of_tendsto' hsub (fun k => (hX (φ k)).2.1),
    le_of_tendsto' hh (fun k => (hX (φ k)).2.2.1),?_⟩
  have hupper := (he.comp hg).const_add δ
  rw [add_zero] at hupper
  exact le_of_tendsto_of_tendsto' ((hm.comp hg).sub
    ((tendsto_const_nhds (x:=L d+b)).sub hlog)).abs hupper (fun k => (hX (φ k)).2.2.2)

end
end Transition.Field
#print axioms Transition.Field.profile_closed
