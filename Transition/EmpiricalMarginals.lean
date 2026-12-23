import Transition.Clock
import Mathlib.Topology.Sequences
import Mathlib.Topology.Bases

namespace Transition.Empirical
open Classical Finset Filter P8Hardcore Set
open scoped Topology

variable {A : ℕ → Type} [∀ r, Fintype (A r)]

/-- Consistency of finite neighborhood marginals under radius restriction. -/
def ConsistentMarginals (restrict : ∀ r, A (r+1) → A r) (p : ∀ r, A r → ℝ) : Prop :=
  (∀ r, IsProbability (p r)) ∧
    ∀ r a, p r a = ∑ t with restrict r t = a, p (r+1) t

/-- All finite neighborhood marginals of a sequence have a common convergent
subsequence. Normalization and every finite cylinder consistency equation
hold in the limit. -/
theorem marginal_subsequence (restrict : ∀ r, A (r+1) → A r)
    (p : ℕ → ∀ r, A r → ℝ) (hp : ∀ i, ConsistentMarginals restrict (p i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : ∀ r, A r → ℝ,
      Tendsto (p ∘ φ) atTop (𝓝 q) ∧ ConsistentMarginals restrict q := by
  let E := {q : ∀ r, A r → ℝ | ∀ r a, q r a ∈ Icc (0:ℝ) 1}
  have hcompact : IsCompact E :=
    isCompact_pi_infinite
      (s := fun r : ℕ => {f : A r → ℝ | ∀ a, f a ∈ Icc (0:ℝ) 1})
      (fun r => isCompact_pi_infinite (s := fun _ : A r => Icc (0:ℝ) 1) (fun _ => isCompact_Icc))
  have hE (i : ℕ) : p i ∈ E := by
    intro r a
    have hi := (hp i).1 r
    exact ⟨hi.1 a,(single_le_sum (fun x _ => hi.1 x) (mem_univ a)).trans_eq hi.2⟩
  obtain ⟨q,hq,φ,hφ,hl⟩ := hcompact.tendsto_subseq hE
  have hc (r : ℕ) (a : A r) : Tendsto (fun i => p (φ i) r a) atTop (𝓝 (q r a)) := by
    have hcont : Continuous (fun q : ∀ r, A r → ℝ => q r a) :=
      (continuous_apply a).comp (continuous_apply r)
    exact (hcont.tendsto q).comp hl
  refine ⟨φ,hφ,q,hl,⟨fun r => ⟨fun a => (hq r a).1,?_⟩,?_⟩⟩
  · have hs := tendsto_finset_sum (Finset.univ : Finset (A r)) (fun a _ => hc r a)
    have hone : Tendsto (fun i => ∑ a, p (φ i) r a) atTop (𝓝 (1:ℝ)) :=
      tendsto_const_nhds.congr (fun i => ((hp (φ i)).1 r).2.symm)
    exact tendsto_nhds_unique hs hone
  · intro r a
    have hs := tendsto_finset_sum (Finset.univ.filter fun t => restrict r t = a)
      (fun t _ => hc (r+1) t)
    have he := (hc r a).congr (fun i => (hp (φ i)).2 r a)
    exact tendsto_nhds_unique he hs

/-- Every cylinder of positive limiting mass has an infinite consistent
continuation, with a positive marginal at every successive radius. -/
theorem positive_cylinder_continuation {restrict : ∀ r, A (r+1) → A r}
    {p : ∀ r, A r → ℝ} (hp : ConsistentMarginals restrict p)
    {r : ℕ} {a : A r} (ha : 0 < p r a) :
    ∃ x : ∀ k : ℕ, A (r+k), x 0 = a ∧
      (∀ k, 0 < p (r+k) (x k)) ∧
      ∀ k, restrict (r+k) (x (k+1)) = x k := by
  have hnext (j : ℕ) (b : {b : A j // 0 < p j b}) :
      ∃ c : {c : A (j+1) // 0 < p (j+1) c}, restrict j c = b.val := by
    by_contra! hn
    have hn' : ∀ c ∈ Finset.univ.filter (fun c => restrict j c = b.val), p (j+1) c ≤ 0 := by
      intro c hc
      by_contra! h
      exact hn ⟨c,h⟩ (mem_filter.mp hc).2
    exact (not_le_of_gt b.property) ((hp.2 j b.val).trans_le (sum_nonpos hn'))
  let tail : ∀ k : ℕ, {b : A (r+k) // 0 < p (r+k) b} :=
    Nat.rec (motive := fun k => {b : A (r+k) // 0 < p (r+k) b}) ⟨a,ha⟩
      (fun k x => Classical.choose (hnext (r+k) x))
  refine ⟨fun k => (tail k).val,?_,(fun k => (tail k).property),?_⟩
  · simp [tail]
  · intro k
    exact Classical.choose_spec (hnext (r+k) (tail k))

end Transition.Empirical

#print axioms Transition.Empirical.marginal_subsequence
#print axioms Transition.Empirical.positive_cylinder_continuation
