import Transition.RateShellL2
import Transition.RateBandLocal

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory
open scoped Topology
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {d : ℕ}

def coord (x : Star d) : Option (Fin d) → ℝ
  | none => x.1
  | some i => x.2 i

/-- Each exterior only needs the defining test identity for its one-site
conditional marginal. No limiting sigma field is assumed. -/
structure Shell (ν : Measure Ω) (spin : Option (Fin d) → Ω → ℝ)
    (m : Option (Fin d) → ℕ → MeasurableSpace Ω) (u : ℕ → Ω → Star d) : Prop where
  bounded : ∀ k ω i, 0 ≤ coord (u k ω) i ∧ coord (u k ω) i ≤ 1
  sub : ∀ i k, m i k ≤ ‹MeasurableSpace Ω›
  nested : ∀ i, Antitone (m i)
  adapted : ∀ i k, Measurable[m i k] (fun ω => coord (u k ω) i)
  conditional : ∀ i k (f : Ω → ℝ), Measurable[m i k] f →
    (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) →
    (∫ ω, coord (u k ω) i * f ω ∂ν) = ∫ ω, spin i ω*f ω ∂ν

variable {spin : Option (Fin d) → Ω → ℝ} {m : Option (Fin d) → ℕ → MeasurableSpace Ω}
  {u : ℕ → Ω → Star d}

theorem Shell.converges (h : Shell ν spin m u) :
    ∃ x : Ω → Star d, Measurable x ∧
      ∀ i, TendstoInMeasure ν (fun k ω => coord (u k ω) i) atTop (fun ω => coord (x ω) i) := by
  have he (i : Option (Fin d)) : ∃ g : Ω → ℝ, Measurable g ∧
      TendstoInMeasure ν (fun k ω => coord (u k ω) i) atTop g := by
    apply shell_in_measure
    · intro k
      have hf := (h.adapted i k).mono (h.sub i k) le_rfl
      apply MemLp.of_bound hf.aestronglyMeasurable 1
      exact Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (h.bounded k ω i).1]
        exact (h.bounded k ω i).2)
    · intro k j hkj
      have hf := (h.adapted i j).mono (h.nested i hkj) le_rfl
      exact (h.conditional i k _ hf (fun ω => h.bounded j ω i)).trans
        (h.conditional i j _ (h.adapted i j) (fun ω => h.bounded j ω i)).symm
  choose g hg ht using he
  refine ⟨fun ω => (g none ω,fun j => g (some j) ω),
    (hg none).prodMk (measurable_pi_lambda _ (fun j => hg (some j))),?_⟩
  intro i
  cases i
  · exact ht none
  · exact ht _

theorem Shell.subsequence (h : Shell ν spin m u) :
    ∃ (x : Ω → Star d) (φ : ℕ → ℕ), Measurable x ∧ StrictMono φ ∧
      ∀ᵐ ω ∂ν, Tendsto (fun k => u (2*φ k) ω) atTop (𝓝 (x ω)) ∧
        Tendsto (fun k => u (2*φ k+1) ω) atTop (𝓝 (x ω)) := by
  obtain ⟨x,hx,ht⟩ := h.converges
  let t := fun (b : Bool) (k : ℕ) => if b then 2*k+1 else 2*k
  have ht' (b : Bool) : Tendsto (t b) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    unfold t
    change k ≤ _
    split <;> omega
  have hh (j : Bool × Option (Fin d)) :
      TendstoInMeasure ν (fun k ω => coord (u (t j.1 k) ω) j.2)
        atTop (fun ω => coord (x ω) j.2) := (ht j.2).comp (ht' j.1)
  obtain ⟨φ,hφ,h₁⟩ := common_subsequence hh
  refine ⟨x,φ,hx,hφ,?_⟩
  filter_upwards [h₁] with ω hw
  have he (b : Bool) : Tendsto (fun k => u (t b (φ k)) ω) atTop (𝓝 (x ω)) := by
    have hf : Tendsto (fun k => (u (t b (φ k)) ω).1) atTop (𝓝 (x ω).1) := hw (b,none)
    have hs : Tendsto (fun k => (u (t b (φ k)) ω).2) atTop (𝓝 (x ω).2) :=
      tendsto_pi_nhds.mpr (fun j => hw (b,some j))
    exact hf.prodMk_nhds hs
  exact ⟨he false,he true⟩

end
end Transition.Band
#print axioms Transition.Band.Shell.subsequence
