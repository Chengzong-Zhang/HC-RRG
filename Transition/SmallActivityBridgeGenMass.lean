import Transition.SmallActivityBridgeGenProduct
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
def genMass (b : ℕ) (l q : ℝ) (k : ℕ) (c : Bool) :=
  parentObservation (generationPosterior b l q k).1 (generationPosterior b l q k).2 q c

theorem genMass_zero (_hq : 0 < q) (hu : q < 1) (c b : Bool) (l : ℝ) (d : ℕ) :
    genMass d l q 0 c b =
      (if b then (if c then 0 else q) else 1-(if c then 0 else q)) := by
  have hm : 1-q ≠ 0 := (sub_pos.mpr hu).ne'
  cases c <;> cases b <;>
    simp [genMass,parentObservation,generationPosterior,conditionalObservation,hm]

theorem genMass_succ (b k : ℕ) (c : Bool) (hl : 0 < l)
    (hq : 0 < q) (hu : q < 1) (hf : l*(1-q)^b*(1-q) = q)
    (w : Fin b → Generation b k) :
    genMass b l q (k+1) c w =
      (1-(if c then 0 else q)) * (∏ j, genMass b l q k false (w j)) +
      (if c then 0 else q) * (∏ j, genMass b l q k true (w j)) := by
  obtain ⟨h₁,h₂⟩ := generation_conditionals_succ b k hl.le hq hu hf w
  unfold genMass
  change _ = (1-(if c then 0 else q)) * productWeight (generationPosterior b l q k).1 w +
    (if c then 0 else q) * productWeight
      (conditionalObservation (generationPosterior b l q k).1 (generationPosterior b l q k).2
        q false) w
  rw [← h₁,← h₂]
  cases c
  · simp only [parentObservation,Bool.false_eq_true,if_false,conditionalObservation,if_true]
    field_simp [hq.ne',(sub_pos.mpr hu).ne']
    ring
  simp [parentObservation]

theorem split_coord {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (A : Set Ω) (hA : MeasurableSet A) (f : Ω → Bool) (hf : Measurable f) :
    ν.real A = ν.real (A ∩ {t | f t = false}) + ν.real (A ∩ {t | f t = true}) := by
  rw [← measureReal_union]
  · apply congrArg ν.real
    ext t
    cases h : f t <;> simp [h]
  · exact Set.disjoint_left.mpr fun _ h k => Bool.false_ne_true (h.2.symm.trans k.2)
  exact hA.inter (hf (measurableSet_singleton _))

theorem Markov.gen (h : Markov T N a μ l p q)
    (k : ℕ) (v : V) (i : Fin d) (c : Bool) (A : Set (V → Bool))
    (ho : Outside A (Side a v i)) (hc : ∀ t ∈ A, t v = c)
    (w : Generation (d-1) k) :
    μ.real (A ∩ genEvent a k v i w) = μ.real A * genMass (d-1) l q k c w := by
  letI := h.prob
  induction k generalizing v i c A with
  | zero =>
    change Bool at w
    rw [genMass_zero h.pos h.lt]
    exact h.child _ _ _ _ _ ho hc
  | succ k ih =>
    change Fin (d-1) → Generation (d-1) k at w
    have he (b : Bool) :
        μ.real ((A ∩ genEvent a (k+1) v i w) ∩ {t | t (N v i) = b}) =
        μ.real A * (if b then (if c then 0 else q) else 1-(if c then 0 else q)) *
          ∏ j, genMass (d-1) l q k b (w j) := by
      rw [Set.inter_right_comm,h.gen_product k v i b w (fun j => genMass (d-1) l q k b (w j))
        (fun j B hB hB' => ih _ _ b B hB hB' (w j)) A ho,h.child v i A c b ho hc]
    obtain ⟨S,hs,_⟩ := ho
    rw [split_coord μ (A ∩ genEvent a (k+1) v i w) (hs.measurable.inter (generation_pattern a (k+1) v i w).measurable)
      _ (measurable_pi_apply (N v i)),he false,he true,genMass_succ _ _ c h.activity h.pos h.lt h.fix]
    simp only [Bool.false_eq_true,if_false,if_true,mul_add,mul_assoc]
end
end Transition.Table
#print axioms Transition.Table.Markov.gen