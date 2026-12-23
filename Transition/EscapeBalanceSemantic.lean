import Transition.EscapeTestEnergy

namespace Transition.EscapeMarks
open Classical Real Finset Filter P8Hardcore MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000

variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)}
  {S : ∀ i, Finset (Fin (n i))} {w : ℕ → ℝ} {f : ∀ i, State (G i) → ℝ}

theorem row_coordinates {μ : Measure (Row d)} [IsProbabilityMeasure μ]
    (r : SharpDegree d) (hh : ∀ i, FlowData d (G i) (S i) (w i))
    {z : ℝ} (hw : Tendsto w atTop (𝓝 z))
    (hf : ∀ i, normSq (law (G i) (w i)) (f i) = 1)
    (hl : RowLimit d G S w f μ) :
    ∀ᵐ x ∂μ, x.1 = z ∧ x.2.1 = z/(1+z) := by
  have hz : 0 ≤ z := ge_of_tendsto hw (Eventually.of_forall fun i => (hh i).hw.le)
  let D (u : ℝ) := (u-z)^2 + (u/(1+u)-z/(1+z))^2
  let g (x : Row d) := (x.1-z)^2 + (x.2.1-z/(1+z))^2
  have hg : Continuous g := by unfold g;fun_prop
  have hn (x : Row d) : 0 ≤ g x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi := hg.continuousOn.integrableOn_compact (μ := μ)
    (show IsCompact (rows d) from isCompact_Icc)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hl.1] at hi
  have hθ := hw.div (hw.const_add 1) (by positivity : 1+z ≠ 0)
  have hD : Tendsto (fun i => D (w i)) atTop (𝓝 0) := by
    simpa only [D,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] using
      (((hw.sub_const z).pow 2).add ((hθ.sub_const (z/(1+z))).pow 2))
  have he (i : ℕ) : rowAverage (G i) (S i) (w i) (f i) g = D (w i) := by
    change P8Hardcore.mean (law (G i) (w i)) (fun X => (f i X)^2 * D (w i)) = _
    calc
      _ = normSq (law (G i) (w i)) (f i) * D (w i) := by
        unfold normSq P8Hardcore.mean
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = _ := by rw [hf,one_mul]
  have h0 := tendsto_nhds_unique (hl.test r hh hg) (hD.congr (fun i => (he i).symm))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h0] with x hx
  change (x.1-z)^2 + (x.2.1-z/(1+z))^2 = 0 at hx
  constructor
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [hx,sq_nonneg (x.1-z),sq_nonneg (x.2.1-z/(1+z))]
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [hx,sq_nonneg (x.1-z),sq_nonneg (x.2.1-z/(1+z))]

def displayed (d : ℕ) (z a : ℝ) (x : ℕ → ℝ) :=
  let θ := z/(1+z)
  let ρ := 1-θ
  let F := (d:ℝ)*z*exp (-a-θ*x 0)
  let ε := (d:ℝ)^(-0.202:ℝ)
  a ≥ F*(1-ε) ∧ x 1 ≥ F*(ρ*x 0-ε) ∧
    ∀ i : ℕ, 1 ≤ i → i < ⌊0.001*Real.log d⌋₊ → ((i:ℝ)+1)*x (i+1) ≥ F*(x i-ε)

theorem displayed_of_balance {z : ℝ} {x : Row d} (hd : 0 < d)
    (hz : x.1 = z) (hθ : x.2.1 = z/(1+z)) (hb : Balance x) :
    displayed d z x.2.2.2.1 (column x) := by
  have he : (d:ℝ)^(-0.202:ℝ) = eps d := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hd),eps,L,mul_comm]
  simpa only [displayed,he,Balance,activity,hz,hθ,K,L,ge_iff_le] using hb

/-- Uniform high probability version of the two displayed limit inequalities.
The graph event precedes all sequences, eigenvalue-independent test functions,
anchor choices and activity tilts, even outside the escape window. -/
def EscapeBalanceSemantic : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ E, WithHighProbabilityDegree d E ∧
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (S : ∀ i, Finset (Fin (n i)))
      (w : ℕ → ℝ) (z : ℝ) (f : ∀ i, State (G i) → ℝ)
      (μ : Measure (Row d)), IsProbabilityMeasure μ →
      Tendsto n atTop atTop → (∀ i, 0 < n i) → (∀ i, E (n i) (G i)) →
      (∀ i v, ((G i).neighborSet v).ncard = d) →
      (∀ i, (G i).IsIndepSet (S i : Set (Fin (n i)))) →
      Tendsto w atTop (𝓝 z) → (∀ i, 0 < w i ∧ w i ≤ 1.05) →
      (∀ i, normSq (law (G i) (w i)) (f i) = 1) →
      (∀ i X, f i X ≠ 0 → ((X.val \ S i).card:ℝ) ≤ 0.02*L d*N (n i) d) →
      Tendsto (fun i => dirichlet (law (G i) (w i)) (heatBath (G i) (w i)) (f i))
        atTop (𝓝 0) →
      (∀ g : Row d → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun i => rowAverage (G i) (S i) (w i) (f i) g) atTop (𝓝 (∫ x, g x ∂μ))) →
      ∀ᵐ x ∂μ, displayed d z x.2.2.2.1 (column x)

theorem escape_balance_semantic_proved : EscapeBalanceSemantic := by
  filter_upwards [sharp_degree,birth_conclusion_proved] with d r h
  refine ⟨BirthConclusion d,h,?_⟩
  intro n G S w z f μ hμ hn hn' he hreg hS hw hw' hf hs hD hl
  have hh (i : ℕ) : FlowData d (G i) (S i) (w i) :=
    ⟨hn' i,(hw' i).1,(hw' i).2,fun v => (hreg i v).le,he i,hS i⟩
  have hL := weak_row_limit r hh hl
  filter_upwards [row_coordinates r hh hw hf hL,escape_balance_limit r hn hh hw hf hs hD hL]
    with x hx hb
  exact displayed_of_balance r.hd hx.1 hx.2 hb


end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.row_coordinates
#print axioms Transition.EscapeMarks.escape_balance_semantic_proved
