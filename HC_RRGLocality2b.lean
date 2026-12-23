import Transition.PaperProof
import Transition.Windows
import Transition.RelaxedKernel

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

-- A genuine single-site support proof, not an assumption on the chain.
theorem heatBath_jump {n : ℕ} (G : Graph n) {z : ℝ} (hz : 0 < z)
    (X Y : State G) (hxy : 0 < heatBath G z X Y) :
    (X.val \ Y.val).card + (Y.val \ X.val).card ≤ 1 := by
  have he : ∃ i : Fin n, eraseState G X i = eraseState G Y i := by
    by_contra! h
    have hzsite (i : Fin n) : siteKernel G (fun _ => z) i X Y = 0 := by
      simp [siteKernel,siteFiber,Ne.symm (h i)]
    simp [heatBath,if_neg hz.ne',hzsite] at hxy
  obtain ⟨i,hi⟩ := he
  have hmem (j : Fin n) (hj : j ≠ i) : j ∈ X.val ↔ j ∈ Y.val := by
    have h := congrArg (fun A : State G => j ∈ A.val) hi
    simpa [eraseState, Finset.mem_erase, hj] using (Iff.of_eq h)
  have hsub : (X.val \ Y.val) ∪ (Y.val \ X.val) ⊆ {i} := by
    intro j hj
    simp only [mem_union,mem_sdiff,mem_singleton] at hj ⊢
    by_cases hne : j = i
    · exact hne
    · exfalso
      rcases hj with h | h
      · exact h.2 ((hmem j hne).mp h.1)
      · exact h.2 ((hmem j hne).mpr h.1)
  have hdis : Disjoint (X.val \ Y.val) (Y.val \ X.val) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,Finset.card_singleton] at hcard
  exact hcard

-- The smallest allowed v is positive at fixed d, so one size threshold
-- works for every v at or above K v_* (including the left endpoint).
theorem uniform_jump_budget {d : ℕ} (hd : 1 < d) {K c' : ℝ}
    (hK : 0 < K) (hc' : 0 < c') :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, K*width d ≤ v →
      (1:ℝ) ≤ c'*Real.sqrt (v/L d)*N n d := by
  have hL : 0 < L d := log_pos_degree hd
  have hw : 0 < width d := by unfold width power; positivity
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a := c'*Real.sqrt (K*width d/L d)/d
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/a))] with n hn
  intro v hv
  have hv' : Real.sqrt (K*width d/L d) ≤ Real.sqrt (v/L d) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hv hL.le)
  have h1 : (1:ℝ) ≤ a*n := by
    have h := (div_le_iff₀ ha).mp hn
    simpa [mul_comm] using h
  calc
    1 ≤ a*n := h1
    _ = c'*Real.sqrt (K*width d/L d)*N n d := by unfold a N; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' hc'.le) (by unfold N; positivity)

end
end HC_RRG

#print axioms HC_RRG.heatBath_jump
#print axioms HC_RRG.uniform_jump_budget
