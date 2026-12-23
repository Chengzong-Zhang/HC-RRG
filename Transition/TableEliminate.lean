import Transition.TableRemote
import Transition.TablePanel
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}



variable [Countable V] [IsProbabilityMeasure ν] {γ : ℝ}

omit [Countable V] [IsProbabilityMeasure ν] in
theorem residual_bound (hx : Bounded B x) (hl : 0 < l) (hγ : 0 < γ)
    (T : SimpleGraph V) (N : V → Fin d → V) (J : Finset V) (o : V) :
    |γ*(mark o x-orbitAvg T N l J o x)^2 - l*changeSum N o J x| ≤
      γ*(2*B)^2 + l*(J.card*(2*B)^2) := by
  have h₁ := (abs_sub _ _).trans ((add_le_add (hx.mark_bound o)
    (avg_bound T N hl J o hx)).trans_eq (two_mul B).symm)
  have h₂ : 0 ≤ changeSum N o J x := sum_nonneg fun _ _ => change_nn _ _ _ _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hγ.le (sq_nonneg _)),abs_of_nonneg (mul_nonneg hl.le h₂)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2) hγ.le)
    (mul_le_mul_of_nonneg_left (change_bound N o J hx) hl.le)

theorem projected_bound (hr : Reversible N ν l) (hb : ∀ᵐ x ∂ν, Bounded B x)
    (hN : TreePorts T N) (hγ : 0 < γ) (hp : UniformPanel T l γ)
    (hf : MemLp (mark o) 2 ν) (J : Finset V) :
    γ*‖hf.toLp _ - conditional hf ↑J‖^2 ≤ l*∑ i ∈ J, ∫ x, changeCost N o i x ∂ν := by
  have hm := avg_measurable T N l J o
  have h₀ := ((mark_scalar N).1 o).measurable
  have ha : MemLp (orbitAvg T N l J o) 2 ν := by
    apply MemLp.of_bound hm.aestronglyMeasurable B
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    exact avg_bound T N hr.positive J o hx
  have hfix : FixedOn ν ↑J (orbitAvg T N l J o) := fun i hi =>
    hr.perfect.mono fun _ hx => hx.avg_fixed T l o (Moves.step hi _)
  refine (mul_le_mul_of_nonneg_left (conditional_le hf ha hm hfix) hγ.le).trans ?_
  have h := pooled_le (J:=J) hr hN
    ((measurable_const.mul ((h₀.sub hm).pow_const (2:ℕ))).sub
      (measurable_const.mul (change_continuous N o J).measurable))
    (hb.mono fun _ hx => residual_bound hx hr.positive hγ T N J o)
    (fun A hA => hr.perfect.mono fun _ hx ha => chart_residual hx hN hA ha hr.positive hp o)
  have h₂ : Integrable (changeSum N o J) ν :=
    integrable_finset_sum _ fun i _ => integrable_change hb N o i
  have h₁ : Integrable (fun x => (mark o x - orbitAvg T N l J o x)^2) ν := (hf.sub ha).integrable_sq
  rw [integral_sub (h₁.const_mul γ) (h₂.const_mul l),integral_const_mul,integral_const_mul,
      sub_nonpos] at h
  unfold changeSum at h
  rw [integral_finset_sum _ fun i _ => integrable_change hb N o i] at h
  exact h

theorem eliminate (hr : Reversible N ν l) (hb : ∀ᵐ x ∂ν, Bounded B x)
    (hs : Summable (fun j => ∫ x, remoteCost T N o l j x ∂ν))
    (hT : T.IsTree) (hN : TreePorts T N) (hd : 3 ≤ d)
    (hreg : ∀ v, (T.neighborSet v).ncard = d) (hl' : l ≤ 1.05)
    (φ : ℕ ↪ V) (hφ : ∀ i, o ≠ φ i ∧ ¬T.Adj o (φ i)) (c : ℝ≥0∞) :
    let μ := c • ν.restrict (freeSet N o)
    AEStronglyMeasurable[seen φ μ] (mark o) μ := by
  have hf : MemLp (mark o) 2 ν := by
    apply MemLp.of_bound ((mark_scalar N).1 o).measurable.aestronglyMeasurable B
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    exact hx.mark_bound o
  obtain ⟨γ,hγ,hp⟩ := panel_gap hT hd hreg hr.positive hl'
  refine seen_restrict (tail_measurable hr hN hf hs (mul_pos hr.positive hγ) ?_) _ c
  intro J hJ
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (projected_bound hr hb hN hγ hp hf J) hr.positive.le).trans_eq ?_
  rw [← mul_assoc,← sq,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨i,rfl⟩ := hJ hj
  rw [← integral_const_mul]
  exact integral_congr_ae (hr.perfect.mono fun _ hx => (hx.remote_change hN (hφ i) l).symm)

end
end Transition.Table


#print axioms Transition.Table.eliminate
