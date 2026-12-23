import Transition.SmallActivityEulerTrial
import Transition.SmallActivityBridgeUniform

namespace Transition.Relative
open Classical P8Hardcore Filter
open scoped Topology
noncomputable section

/-- The remaining analytic assertion can be applied directly to Euler
sequences built from failures of the uniform log-Sobolev bound. -/
theorem uniform_lsi_of_euler_exclusion {d : ℕ} (hd : 0 < d)
    (A : ∀ n, Graph n → ℝ → Prop) {E : ∀ n, Graph n → Prop}
    (hA : ∀ n G z, A n G z → 1/(2*(d:ℝ)) ≤ z ∧ z ≤ 1.05)
    {γ : ℝ} (hγ : 0 < γ)
    (hE : WithHighProbabilityDegree d E)
    (hgap : ∀ n G z, E n G → A n G z →
      ∀ f, γ*variance (law G z) f ≤ birthEnergy G (fun _ => z) f)
    (hexclude : ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
        (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      (∀ k i, ((G k).neighborSet i).ncard = d) → RandomMark.Hosts n G →
      (∀ R, Tendsto (fun k => Empirical.badRootFraction (G k) R) atTop (𝓝 0)) →
      (∀ᶠ k in atTop, E (n k) (G k) ∧ A (n k) (G k) (z k) ∧ Euler (G k) (f k) (t k) d (z k) (α k)) →
      Tendsto α atTop (𝓝 0) → False) :
    ∃ C : ℝ, 0 < C ∧ WithHighProbabilityDegree d (fun n G =>
      ∀ z, A n G z → ∀ f, entropySq G z f ≤ C*birthEnergy G (fun _ => z) f) := by
  let a (k : ℕ) := min (γ/32) (1/((k:ℝ)+1))
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have haγ (k : ℕ) : 16*a k < γ := by
    have h : a k ≤ γ/32 := min_le_left _ _
    linarith only [h,hγ]
  let P (k n : ℕ) (G : Graph n) :=
    ∀ z, A n G z → ∀ f, a k * entropySq G z f ≤ birthEnergy G (fun _ => z) f
  have hP (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (hn : ∀ k, 0 < n k)
      (hn' : Tendsto n atTop atTop) (hdeg : ∀ k i, ((G k).neighborSet i).ncard = d)
      (he : ∀ᶠ k in atTop, E (n k) (G k)) (hhost : RandomMark.Hosts n G)
      (htree : ∀ R, Tendsto (fun k => Empirical.badRootFraction (G k) R) atTop (𝓝 0)) :
      ∃ k, P k (n k) (G k) := by
    by_contra! hnone
    have hf (k : ℕ) : ∃ z, A (n k) (G k) z ∧
        ∃ g, birthEnergy (G k) (fun _ => z) g < a k * entropySq (G k) z g := by
      have h := hnone k
      simp only [P,not_forall,Classical.not_imp,not_le] at h
      obtain ⟨z,hz,g,hg⟩ := h
      exact ⟨z,hz,g,hg⟩
    choose z hz using hf
    have ht : ∀ᶠ k in atTop, ∃ (α : ℝ) (f t : State (G k) → ℝ),
        α ≤ a k ∧ Euler (G k) f t d (z k) α := by
      filter_upwards [he] with k hk
      haveI : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
      have hz' := hA _ _ _ (hz k).1
      exact euler_of_failed_bound (G k) hd (fun i => (hdeg k i).le) hz'.1 hz'.2
        hγ (ha k).le (haγ k) (hgap _ _ _ hk (hz k).1) (hz k).2
    obtain ⟨M,hM⟩ := eventually_atTop.mp ht
    choose α' f' t' hb using hM
    let α (k : ℕ) := if h : M ≤ k then α' k h else 0
    let f (k : ℕ) : State (G k) → ℝ := if h : M ≤ k then f' k h else 0
    let t (k : ℕ) : State (G k) → ℝ := if h : M ≤ k then t' k h else 0
    have hdat : ∀ᶠ k in atTop, α k ≤ a k ∧ Euler (G k) (f k) (t k) d (z k) (α k) := by
      filter_upwards [eventually_ge_atTop M] with k hk
      simpa only [α,f,t,dif_pos hk] using hb k hk
    have hα : Tendsto α atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (hdat.mono fun _ hk => hk.2.2.2.2.1) ?_
      exact hdat.mono fun k hk => hk.1.trans (min_le_right _ _)
    exact hexclude n G z α f t hn' hdeg hhost htree
      (by filter_upwards [he,hdat] with k hk hd' ; exact ⟨hk,(hz k).1,hd'.2⟩) hα
  obtain ⟨k,hk⟩ := Empirical.uniform_whp_of_sparse_tree_sequences hd hE hP
  refine ⟨1/a k,by positivity,?_⟩
  intro ε hε
  obtain ⟨M,hM⟩ := hk ε hε
  refine ⟨M,fun n hn he hd' => (hM n hn he hd').trans (prob_mono fun G hg z hz f => ?_)⟩
  rw [one_div,inv_mul_eq_div]
  exact (le_div_iff₀ (ha k)).mpr (by
    simpa only [mul_comm (entropySq G z f)] using hg z hz f)

end
end Transition.Relative

#print axioms Transition.Relative.uniform_lsi_of_euler_exclusion
