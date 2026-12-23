import Transition.BranchPosteriorStep
import Mathlib.Analysis.SpecificLimits.Normed

namespace Transition.BranchPosterior
open Finset P8Hardcore Filter
open scoped Topology
noncomputable section

/-- The bits at depth k of a rooted b-ary branch. -/
def Generation (b : ℕ) : ℕ → Type
  | 0 => Bool
  | k+1 => Fin b → Generation b k

instance generationFintype (b : ℕ) : (k : ℕ) → Fintype (Generation b k)
  | 0 => inferInstanceAs (Fintype Bool)
  | k+1 => by
    letI := generationFintype b k
    exact inferInstanceAs (Fintype (Fin b → Generation b k))

/-- Distribution of the generation and posterior occupation of its root.
Conditional on vacancy, the b branches are sampled independently.
Conditional on occupation, all their roots are forced vacant. -/
def generationPosterior (b : ℕ) (l q : ℝ) :
    (k : ℕ) → ((Generation b k → ℝ) × (Generation b k → ℝ))
  | 0 => (fun (x : Bool) => if x then q else 1-q, fun (x : Bool) => if x then 1 else 0)
  | k+1 =>
    let (μ,W) := generationPosterior b l q k
    let U := packet (fun x => 1-W x) (b := b)
    (observedLaw (productWeight μ) U l q, posterior l ∘ U)

theorem generation_invariants (b : ℕ) {l q : ℝ}
    (hl : 0 ≤ l) (hq : 0 ≤ q) (hq' : q < 1) (hfix : l*(1-q)^b*(1-q) = q) (k : ℕ) :
    let (μ,W) := generationPosterior b l q k
    IsProbability μ ∧ mean μ W = q ∧
      (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧ (0 < k → ∀ x, W x ≤ l/(1+l)) := by
  induction k with
  | zero =>
    change IsProbability (fun x : Bool => if (x : Bool) = true then q else 1-q) ∧
      mean (fun x : Bool => if (x : Bool) = true then q else 1-q) (fun x => if (x : Bool) = true then 1 else 0) = q ∧
      (∀ x : Bool, 0 ≤ (if (x : Bool) = true then (1:ℝ) else 0) ∧ (if (x : Bool) = true then (1:ℝ) else 0) ≤ 1) ∧ _
    refine ⟨⟨fun x => ?_,?_⟩,?_,fun x => ?_,fun h => (Nat.lt_irrefl 0 h).elim⟩
    · cases x <;> simp [hq, hq'.le]
    · simp [Fintype.sum_bool]
    · simp [mean,Fintype.sum_bool]
    · cases x <;> norm_num
  | succ k ih =>
    let μ := (generationPosterior b l q k).1
    let W := (generationPosterior b l q k).2
    have ih' : IsProbability μ ∧ mean μ W = q ∧ (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧
        (0 < k → ∀ x, W x ≤ l/(1+l)) := by simpa only [μ,W,Prod.eta] using ih
    obtain ⟨hprob,hmean,hrange,_⟩ := ih'
    have hs := packet_posterior_step b μ W hprob hl hq hq' hmean hrange hfix
    have hmax : l/(1+l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    simp only [generationPosterior,Prod.eta]
    exact ⟨hs.1,hs.2.1,fun x => ⟨(hs.2.2.1 x).1,(hs.2.2.1 x).2.trans hmax⟩,
      fun _ x => (hs.2.2.1 x).2⟩

def generationVariance (b : ℕ) (l q : ℝ) (k : ℕ) :=
  variance (generationPosterior b l q k).1 (generationPosterior b l q k).2

theorem generationVariance_nonneg (b : ℕ) {l q : ℝ}
    (hl : 0 ≤ l) (hq : 0 ≤ q) (hq' : q < 1) (hfix : l*(1-q)^b*(1-q) = q) (k : ℕ) :
    0 ≤ generationVariance b l q k := by
  have h : IsProbability (generationPosterior b l q k).1 :=
    (generation_invariants b hl hq hq' hfix k).1
  exact sum_nonneg fun x _ => mul_nonneg (h.1 x) (sq_nonneg _)

theorem generation_posterior_decay :
    ∃ B : ℕ, ∀ b ≥ B, ∀ l q : ℝ, 0 ≤ l → l ≤ 2 → 0 ≤ q → q < 1 →
      l*(1-q)^b*(1-q) = q →
      ∀ k : ℕ, generationVariance b l q (k+1) ≤ (1/2:ℝ)^k * generationVariance b l q 1 := by
  -- The uniform coefficient depends on b, l and q alone.
  obtain ⟨B',hB'⟩ := reconstruction_uniform (1/2) (by norm_num)
  refine ⟨B',fun b hb l q hl hl' hq hq' hfix k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    let μ := (generationPosterior b l q (k+1)).1
    let W := (generationPosterior b l q (k+1)).2
    have ha := generation_invariants b hl hq hq' hfix (k+1)
    have hprob : IsProbability μ := ha.1
    have hm : mean μ W = q := ha.2.1
    have hw : ∀ x, 0 ≤ W x ∧ W x ≤ l/(1+l) :=
      fun x => ⟨(ha.2.2.1 x).1,ha.2.2.2 (Nat.zero_lt_succ k) x⟩
    have hM := vacant_second_moment μ W hprob hl hm hw
    have hM₀ : 0 ≤ mean μ (fun x => (1-W x)^2) :=
      sum_nonneg fun x _ => mul_nonneg (hprob.1 x) (sq_nonneg _)
    have hqM : q ≤ l/(1+l) := by
      rw [← hm,mean]
      refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw x).2 (hprob.1 x)).trans_eq ?_
      rw [← sum_mul,hprob.2,one_mul]
    have hstep := (packet_posterior_step b μ W hprob hl hq hq' hm ha.2.2.1 hfix).2.2.2
    have hcoef := hB' b hb l q _ hl hl' hq hqM hM₀ hM hfix
    have hV := generationVariance_nonneg b hl hq hq' hfix (k+1)
    calc
      generationVariance b l q ((k+1)+1) ≤ (1/2:ℝ)*generationVariance b l q (k+1) :=
        hstep.trans (mul_le_mul_of_nonneg_right hcoef hV)
      _ ≤ (1/2:ℝ)*((1/2:ℝ)^k*generationVariance b l q 1) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1/2:ℝ)^(k+1)*generationVariance b l q 1 := by rw [pow_succ]; ring

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.generation_posterior_decay
