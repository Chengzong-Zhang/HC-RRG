import Transition.RateSpinLaw
import Transition.RateGibbsBand

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory P8Hardcore
open scoped Topology
variable {V : Type} {d n : ℕ} {N : V → Fin d → V} {v : V}
  {G : SimpleGraph (Fin n)} {s : Fin n → Bool}

theorem occupied_eq (v : V) (s : V → Bool) :
    readSpin {v} s = (fun _ => true) ↔ s v = true := by
  constructor
  · exact fun h => congrFun h ⟨v,mem_singleton_self _⟩
  · intro h
    funext j
    exact (congrArg s (mem_singleton.mp j.property)).trans h

theorem RandomCover.occupied (c : RandomCover N v G s) :
    c.freq {v} (fun _ => true) = ((univ.filter (fun i => s i = true)).card:ℝ)/n := by
  letI := c.space
  letI := c.prob
  have hh := finite_integral c.law (fun w => c.proj w v) c.measurable
    (fun i => if s i then (1:ℝ) else 0)
  have he : (fun w => if s (c.proj w v) then (1:ℝ) else 0) =
      Set.indicator {w | readSpin {v} (s ∘ c.proj w) = (fun _ => true)} (fun _ => (1:ℝ)) := by
    funext w
    simp [Set.indicator,occupied_eq]
  rw [he,integral_indicator (c.cylinder _ _),setIntegral_const,smul_eq_mul,mul_one] at hh
  unfold freq
  refine hh.symm.trans ?_
  simp only [P8Hardcore.mean,c.uniform,mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
  ring

variable {m : ℕ → ℕ} {H : ∀ k, SimpleGraph (Fin (m k))} {ν : Measure (V → Bool)}

theorem CoverLimit.occupied {t : ∀ k, Fin (m k) → Bool}
    {c : ∀ k, RandomCover N v (H k) (t k)} (ha : CoverLimit N v c ν id) :
    Tendsto (fun k => ((univ.filter (fun i => t k i = true)).card:ℝ)/m k) atTop
      (𝓝 (ν {s | s v = true}).toReal) := by
  have hh := tendsto_pi_nhds.mp (ha.converges {v}) (fun _ => true)
  simpa only [RandomCover.occupied,id_eq,occupied_eq] using hh

theorem CoverLimit.occupation {X : ∀ k, State (H k)}
    {c : ∀ k, RandomCover N v (H k) (fun i => decide (i ∈ (X k).val))}
    (ha : CoverLimit N v c ν id) :
    Tendsto (fun k => (d:ℝ)*((X k).val.card/(m k:ℝ))) atTop
      (𝓝 (d*(ν {s | s v = true}).toReal)) := by
  simpa only [decide_eq_true_eq,filter_univ_mem] using ha.occupied.const_mul (d:ℝ)

end
end Transition.Band
#print axioms Transition.Band.CoverLimit.occupation
