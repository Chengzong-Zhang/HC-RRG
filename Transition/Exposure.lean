import P8Hardcore.Model
namespace Transition
open Finset
noncomputable section
open Classical

/-- Ω is an arbitrary finite set of equiprobable outcomes after preliminary
conditioning. E is the exposure before the last sample. The bad count is
bounded on each fiber. Empty fibers cost zero, no division is used. -/
theorem weighted_failure {Ω E : Type*} [Fintype E] (s : Finset Ω)
    (obs : Ω → E) (bad : Ω → Prop) [DecidablePred bad] (w : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : ℝ) (tail : ∀ x, (((s.filter fun a => obs a = x).filter bad).card : ℝ) ≤
        p * (s.filter fun a => obs a = x).card) :
    (∑ a ∈ s.filter bad, w (obs a)) ≤ p * ∑ a ∈ s, w (obs a) := by
  rw [← sum_fiberwise' (s.filter bad) obs w, ← sum_fiberwise' s obs w, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have eq : (s.filter bad).filter (fun a => obs a = x) =
      (s.filter fun a => obs a = x).filter bad := by ext; simp [and_comm,and_left_comm,and_assoc]
  rw [eq, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tail x) (hw x)

/-- Keep the exceptional first exposure separate. The multiplier depends on
the known surviving count r and uses the previous activity even when the
test was made at the next activity. -/
theorem weighted_layer_bad {Ω E : Type*} [Fintype E] (s : Finset Ω)
    (obs : Ω → E) (good : E → Prop) (bad : Ω → Prop)
    (r : E → ℕ) {w p : ℝ} (hw : 0 ≤ 1+w) (hp : 0 ≤ p)
    (tail : ∀ x, good x → (((s.filter fun a => obs a = x).filter bad).card : ℝ) ≤
        p * (s.filter fun a => obs a = x).card) :
    (∑ a ∈ s.filter (fun a => good (obs a) ∧ bad a), (1+w)^r (obs a)) ≤
      p * ∑ a ∈ s, (1+w)^r (obs a) := by
  apply weighted_failure s obs (fun a => good (obs a) ∧ bad a)
    (fun x => (1+w)^r x) (fun x => pow_nonneg hw _) p
  intro x
  by_cases hg : good x
  · have eq : (s.filter fun a => obs a = x).filter (fun a => good (obs a) ∧ bad a) =
        (s.filter fun a => obs a = x).filter bad := by
      apply filter_congr
      intro a ha
      simp [(mem_filter.mp ha).2,hg]
    rw [eq]
    exact tail x hg
  · have eq : (s.filter fun a => obs a = x).filter (fun a => good (obs a) ∧ bad a) = ∅ := by
      apply filter_false_of_mem
      intro a ha
      simp [(mem_filter.mp ha).2,hg]
    rw [eq,card_empty,Nat.cast_zero]
    exact mul_nonneg hp (Nat.cast_nonneg _)

end
end Transition
