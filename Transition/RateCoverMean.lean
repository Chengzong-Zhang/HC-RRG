import Transition.RateSupport

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Classical Filter MeasureTheory
open scoped Topology
variable {V : Type} {n d : ℕ} {G : Graph n} {l : ℝ}
  {N : V → Fin d → V} {v : V} {s : Fin n → Bool}

/-- A covering law may choose the bijections in an arbitrary dependent
way. Uniformity is only needed for the image of the root. -/
structure RandomCover (N : V → Fin d → V) (v : V) (G : Graph n) (s : Fin n → Bool) where
  W : Type
  space : MeasurableSpace W
  law : @Measure W space
  prob : @IsProbabilityMeasure W space law
  proj : W → V → Fin n
  cover : ∀ᵐ w ∂law, Covers N G (proj w)
  measurable : ∀ i, MeasurableSet[space] {w | proj w v = i}
  uniform : ∀ i, (law {w | proj w v = i}).toReal = 1/n
  cylinder : ∀ (S : Finset V) (a : ↑S → Bool),
    MeasurableSet[space] {w | readSpin S (s ∘ proj w) = a}

def RandomCover.freq (c : RandomCover N v G s) (S : Finset V) (a : ↑S → Bool) :=
  (c.law {w | readSpin S (s ∘ c.proj w) = a}).toReal

theorem RandomCover.mean (c : RandomCover N v G s) (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (l τ : ℝ) (k : ℕ) (F : Row → ℝ) :
    P8Hardcore.mean (c.freq (supportStar N v k)) (F ∘ treeRow τ ∘ starFrom N v l k) =
      rateAvg (F ∘ graphRow G τ (fieldMsg G s l k)) := by
  letI := c.space
  letI := c.prob
  have he (f : Fin n → ℝ) : rateAvg f = ∫ w, f (c.proj w v) ∂c.law := by
    rw [← finite_integral c.law (fun w => c.proj w v) c.measurable f]
    simp only [P8Hardcore.mean,c.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]
  unfold freq
  rw [he,finite_integral c.law _ (c.cylinder _)]
  apply integral_congr_ae
  filter_upwards [c.cover] with w hw
  simp only [Function.comp_apply,star_read,hw.row rev]

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {n' : ℕ → ℕ} {G' : ∀ k, Graph (n' k)} {s' : ∀ k, Fin (n' k) → Bool}

/-- Convergence on every finite cylinder of the spin process, without
adjoining port labels to its sigma algebra. -/
structure CoverLimit (N : V → Fin d → V) (v : V)
    (c : ∀ k, RandomCover N v (G' k) (s' k)) (ν : Measure Ω) (σ : Ω → V → Bool) : Prop where
  measurable : ∀ (S : Finset V) (a : ↑S → Bool), MeasurableSet {ω | readSpin S (σ ω) = a}
  converges : ∀ S : Finset V, Tendsto (fun k => (c k).freq S) atTop
    (𝓝 (fun a => (ν {ω | readSpin S (σ ω) = a}).toReal))

variable {c : ∀ k, RandomCover N v (G' k) (s' k)} {σ : Ω → V → Bool} {τ : ℝ}

theorem CoverLimit.approx (h : CoverLimit N v c ν σ) (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hl : 0 ≤ l) (R : ℕ → ℕ) (x : Ω → Star d) (hx : Measurable x)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v (σ ω) l (R k)) atTop (𝓝 (x ω)))
    (ht : ∀ᵐ z ∂ν.map x, Nonatom τ z) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Approx (n:=n' ∘ φ) (fun k => G' (φ k))
        (fun k => fieldMsg (G' (φ k)) (s' (φ k)) l (R k)) τ (ν.map x) := by
  let S := fun k => supportStar N v (R k)
  refine diagonal_approx (A:=fun k => ↑(S k) → Bool) (G:=G')
    (fun i k => (c i).freq (S k)) (fun k ω => readSpin (S k) (σ ω))
    (fun k => h.measurable (S k)) (fun k => h.converges (S k))
    (fun k => starFrom N v l (R k)) (fun k _ => star_unit hl _ _ _ _)
    x hx ?_ ht (fun i k => fieldMsg (G' i) (s' i) l (R k))
    (fun i k => (c i).mean rev l τ (R k))
  simpa only [S,star_read] using hlim

end
end Transition.Band
#print axioms Transition.Band.CoverLimit.approx
