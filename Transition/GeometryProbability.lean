import Transition.GeometryWitness


namespace Transition
open Real Filter Finset
noncomputable section
open Classical

/-- R2 Lemma 6.3. Uniformity in the two disjoint sets is within a single graph event. -/
def Lemma63 : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ᶠ d in atTop,
    P8Hardcore.WithHighProbabilityDegree d (JointProperty d (jointKappa C))

theorem joint_bound_of_pairing
    (hPair : ∀ {n d : ℕ}, ∀ S T : Finset (Fin n), Disjoint S T →
      0 < n → 0 < d → Even (n*d) → ∀ κ : ℝ, -κ*L d ≤ 0 → ∀ k,
      uniformFunctionPairingProb n d (jointBad d k S T) ≤
        ((n:ℝ)*d+1)^3*exp (jointLogProb n d S.card T.card k κ))
    {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ 0.01) :
    ∀ᶠ d in atTop, P8Hardcore.WithHighProbabilityDegree d (JointProperty d κ) := by
  filter_upwards [large_degree,joint_union hκ hk] with d hd h
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  have hd' := hd.1
  have hl : 0 < L d := by linarith [hd.2]
  have hp : 0 < L d*power d (-κ/3)*3/(4*d) := by unfold power; positivity
  apply function_pairing_whp d _ (fun n => jointFailure d s κ (n:=n) (jointBad d))
  · exact fun _ p hfail => joint_witness hd' hs p hfail
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ),joint_decay d hp hε] with n hn hdec he
    refine (h n hn s hs (jointBad d) ?_).trans hdec
    intro k S T hST
    exact hPair S T hST hn hd' he κ
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hl.le) k

end
end Transition
#print axioms Transition.joint_bound_of_pairing
