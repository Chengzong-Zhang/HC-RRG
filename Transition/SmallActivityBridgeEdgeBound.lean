import Transition.SmallActivityBridgeEdgeCS
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
   {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}

variable {v : V} {i : Fin d}

open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

variable {Ω : Type} [MeasurableSpace Ω] {m : Fin d → Measure Ω}
    {F G R S : Fin d → Ω → ℝ} {X Y : ℝ}

theorem edge_coercive {r a C E H : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hf : EdgeLp m F) (hg : EdgeLp m G) (hu : EdgeLp m R) (hv : EdgeLp m S)
    (hb : -(C*l*a*E) ≤ l^2 * edgeForm m F G)
    (hf' : l * edgeSquare m F ≤ d*a*E) (hg' : l * edgeSquare m G ≤ d*a*E)
    (hu' : l * edgeSquare m R ≤ r*H) (hv' : l * edgeSquare m S ≤ r*H) :
    (1+l-C*l*a)*E + (1-l*r)*H - 2*l*Real.sqrt (d*a*r)*Real.sqrt (E*H) ≤
      (1+l)*E + l^2*edgeForm m (F+R) (G+S) + H := by
  have h₁ := edge_scaled hf hv hl hf' hv'
  have h₂ := edge_scaled hu hg hl hu' hg'
  have h₃ := edge_scaled hu hv hl hu' hv'
  rw [mul_comm (r*H)] at h₂
  rw [← sq,Real.sqrt_sq (mul_nonneg hr hH)] at h₃
  have he : Real.sqrt (d*a*E * (r*H)) = Real.sqrt (d*a*r) * Real.sqrt (E*H) := by
    rw [← Real.sqrt_mul (show 0 ≤ (d:ℝ)*a*r by positivity)]
    congr 1
    ring
  rw [he] at h₁ h₂
  rw [edge_expand hf hg hu hv]
  linarith only [hb,mul_le_mul_of_nonneg_left h₁ hl,mul_le_mul_of_nonneg_left h₂ hl,
    mul_le_mul_of_nonneg_left h₃ hl]

theorem edge_relax {r a C E H ε K : ℝ} (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hc : C*l*a ≤ ε) (hr : l*r ≤ ε) (hs : 2*l*Real.sqrt (d*a*r) ≤ 2*Real.sqrt l+ε)
    (h : (1+l-C*l*a)*E + (1-l*r)*H - 2*l*Real.sqrt (d*a*r)*Real.sqrt (E*H) ≤ K) :
    (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H) ≤ K := by
  linarith only [h,mul_le_mul_of_nonneg_right hc hE,mul_le_mul_of_nonneg_right hr hH,
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (E*H))]

theorem edge_quarter {E H ε : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1.05) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hε : ε ≤ 1/100) :
    (E+H)/4 ≤ (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H) := by
  have hc : 2*Real.sqrt l*Real.sqrt (E*H) ≤ (l*10/7)*E + 7/10*H := by
    have hs := sq_nonneg (10*Real.sqrt l * Real.sqrt E - 7*Real.sqrt H)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hl,Real.sq_sqrt hE,mul_pow,Real.sq_sqrt hH] at hs
    rw [Real.sqrt_mul hE]
    linarith only [hs]
  have he : 2*Real.sqrt (E*H) ≤ E+H := by
    have hs := sq_nonneg (Real.sqrt E - Real.sqrt H)
    rw [sub_sq,Real.sq_sqrt hE,Real.sq_sqrt hH] at hs
    rw [Real.sqrt_mul hE]
    linarith only [hs]
  linarith only [hc,he,hE,hH,mul_le_mul_of_nonneg_right hl' hE,mul_le_mul_of_nonneg_right hε hE,
    mul_le_mul_of_nonneg_right hε hH,mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg (E*H))]
end
end Transition.Table
#print axioms Transition.Table.edge_coercive
#print axioms Transition.Table.edge_quarter
