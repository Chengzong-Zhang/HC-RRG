import Transition.RateGibbsBand
namespace Transition.Field
noncomputable section
open Band Real Finset Classical Filter MeasureTheory
open scoped Topology
variable {d : ℕ} {l q : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν]
  {spin : Option (Fin d) → Ω → ℝ} {m : Option (Fin d) → ℕ → MeasurableSpace Ω}
  {u : ℕ → Ω → Star d} {φ : ℕ → ℕ}

theorem shell_constant (h : Shell ν spin m u) (hφ : StrictMono φ)
    (he : ∀ i, Tendsto (fun k => ∫ ω, |Band.coord (u (2*φ k) ω) i-q| ∂ν) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂ν, ∀ i, Tendsto (fun k => Band.coord (u (2*ψ k+1) ω) i) atTop (𝓝 q) := by
  obtain ⟨x,hx,ht⟩ := h.converges
  let t := fun (b : Bool) (k : ℕ) => if b then 2*φ k+1 else 2*φ k
  have ht' (b : Bool) : Tendsto (t b) atTop atTop := by
    apply tendsto_atTop_mono _ hφ.tendsto_atTop
    intro k
    unfold t
    split <;> omega
  have hh (j : Bool × Option (Fin d)) :
      TendstoInMeasure ν (fun k ω => Band.coord (u (t j.1 k) ω) j.2)
        atTop (fun ω => Band.coord (x ω) j.2) := (ht j.2).comp (ht' j.1)
  obtain ⟨ψ,hψ,h₁⟩ := common_subsequence hh
  have hz (i : Option (Fin d)) : ∀ᵐ ω ∂ν, Band.coord (x ω) i = q := by
    have hb (k) (ω) : |Band.coord (u k ω) i-q| ≤ 1+|q| := by
      obtain ⟨h₀,h₀'⟩ := h.bounded k ω i
      exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg h₀]) le_rfl)
    let Y := fun k ω => |Band.coord (u (2*φ (ψ k)) ω) i-q|
    have hm (k) : Measurable (Y k) :=
      (((h.adapted i _).mono (h.sub i _) le_rfl).sub measurable_const).norm
    have ha : ∀ᵐ ω ∂ν, Tendsto (fun k => Y k ω) atTop (𝓝 |Band.coord (x ω) i-q|) :=
      h₁.mono fun _ hw => ((hw (false,i)).sub_const q).abs
    have hd : Tendsto (fun k => ∫ ω, Y k ω ∂ν) atTop
        (𝓝 (∫ ω, |Band.coord (x ω) i-q| ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1+|q|)
        (fun k => (hm k).aestronglyMeasurable) (integrable_const _) ?_ ha
      intro k
      exact Eventually.of_forall fun ω => by
        unfold Y
        rw [Real.norm_eq_abs,abs_abs]
        exact hb _ _
    have hm' : Measurable (fun ω => Band.coord (x ω) i) := by
      cases i
      · exact hx.fst
      · exact (measurable_pi_apply _).comp hx.snd
    have hi : Integrable (fun ω => |Band.coord (x ω) i-q|) ν := by
      refine (integrable_const (μ:=ν) (1+|q|)).mono'
        (hm'.sub measurable_const).norm.aestronglyMeasurable ?_
      filter_upwards [ha] with ω hw
      rw [Real.norm_eq_abs,abs_abs]
      exact le_of_tendsto' hw (fun _ => hb _ _)
    have h₀ := tendsto_nhds_unique hd ((he i).comp hψ.tendsto_atTop)
    have h₂ := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp h₀
    exact h₂.mono fun _ hh' => sub_eq_zero.mp (abs_eq_zero.mp hh')
  refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
  filter_upwards [h₁,ae_all_iff.mpr hz] with ω hw hw'
  intro i
  rw [← hw' i]
  exact hw (true,i)

end
end Transition.Field
#print axioms Transition.Field.shell_constant

