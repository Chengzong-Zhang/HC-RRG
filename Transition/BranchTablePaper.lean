import Transition.BranchTableLog
import Transition.BranchTableRealize

namespace Transition.EdgeTable

noncomputable section
open Classical Finset Relaxed.Endpoint
set_option maxHeartbeats 900000

variable {n d : ℕ}

attribute [local instance] fourColorOrder

/-- A symmetric integer table with the correct color margins and even
diagonal is realizable. Its uniform-pairing probability has the displayed
relative-entropy exponent, with a uniform explicit error. -/
theorem feasible_four_color_table_log (f : Stub n d → Color) (T : Color × Color → ℕ)
    (hn : 0 < n) (hd : 0 < d) (hs : ∀ i j, T (i,j) = T (j,i))
    (he : ∀ i, Even (T (i,i))) (hm : ∀ i, ∑ j, T (i,j) = colorCount f i) :
    let R := fun a => (T a:ℝ)/((n:ℝ)*d)
    let Q := fun i => (colorCount f i:ℝ)/((n:ℝ)*d)
    ∃ p : Match (Stub n d), colorCount (label f p) = T ∧
      0 < tableProb f p ∧
      |Real.log (tableProb f p) + (n:ℝ)*d*kl R (fun a => Q a.1 * Q a.2)/2| ≤
        21*(1+Real.log ((n:ℝ)*d)) := by
  obtain ⟨p, hp⟩ := realize_table T f hs he hm
  refine ⟨p, hp, tableProb_pos f p, ?_⟩
  have h := four_color_table_log f p hn hd
  dsimp only at h ⊢
  have hR : empirical (label f p) = fun a => (T a:ℝ)/((n:ℝ)*d) := by
    funext a
    simp only [empirical_eq, hp, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hR] at h
  simpa only [empirical_eq, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h

end
end Transition.EdgeTable

#print axioms Transition.EdgeTable.feasible_four_color_table_log
