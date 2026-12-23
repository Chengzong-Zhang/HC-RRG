import Transition.GeometryWitness

namespace Transition
noncomputable section
open Real Filter Finset Classical

/-- R2 1424–1431 using an explicit count of ordered adjacent vertex pairs.
The probability is over the full finite set of labelled regular simple graphs. -/
def JointSemantic (C : ℝ) (d n : ℕ) (G : SimpleGraph (Fin n)) :=
  let κ := (0.000001/(C+1))^2/10000
  let M := (n:ℝ)/d
  let e := fun (S T : Finset (Fin n)) => (((S ×ˢ T).filter (fun ij => G.Adj ij.1 ij.2)).card:ℝ)
  ∀ s : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 →
  ∀ S T : Finset (Fin n), Disjoint S T →
    let r := (S.card:ℝ)/M
    let u := (T.card:ℝ)/M
    let t := e S S/(2*M)
    1.9*Real.log d ≤ r → r ≤ 2.02*Real.log d →
    e S T ≤ 0.001*Real.log d*T.card →
    r+u/2 ≤ s+2*κ*t+(d:ℝ)^(-κ/3)

def Lemma63Semantic : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ D : ℕ, ∀ d ≥ D,
    (∃! s : ℝ, 0 < s ∧ Real.log (exp 1*d/s) = s/2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
    let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧
    1-ε ≤ ((univ.filter (fun G : Ω => JointSemantic C d n G.val)).card:ℝ)/Fintype.card Ω

theorem joint_semantic_eq (C : ℝ) (d n : ℕ) :
    JointSemantic C d n = JointProperty d (jointKappa C) n := by
  funext G
  apply propext
  unfold JointSemantic JointProperty Scale
  dsimp only
  simp only [← jointEdges_cut,jointEdges,and_imp]
  rfl

theorem joint_semantic_of_whp
    (h : ∀ C : ℝ, 1 ≤ C → ∀ᶠ d in atTop,
      P8Hardcore.WithHighProbabilityDegree d (JointProperty d (jointKappa C))) :
    Lemma63Semantic := by
  intro C hC
  apply eventually_atTop.mp
  filter_upwards [large_degree,h C hC] with d hd hh
  constructor
  · obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
    exact ⟨s,hs,fun _ hx => scale_unique hd.1 hx hs⟩
  · intro ε hε
    obtain ⟨n₀,h₀⟩ := hh (min ε (1/2)) (by positivity)
    refine ⟨n₀,fun n hn he hd' => ?_⟩
    have hp := h₀ n hn he hd'
    unfold P8Hardcore.uniformProb at hp
    rw [← joint_semantic_eq C] at hp
    constructor
    · change 0 < Fintype.card (P8Hardcore.RegularGraph d n)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
      linarith [min_le_right ε (1/2)]
    · exact (sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp

end
end Transition
#print axioms Transition.joint_semantic_of_whp
