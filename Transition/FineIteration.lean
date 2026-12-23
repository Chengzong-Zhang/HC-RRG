import Transition.Normalize
namespace Transition
open Real Finset
noncomputable section
open Classical
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (S : Finset V) (σ : Bool)

omit [Fintype V] [Nonempty V] in
/-- The per-step cost needs no positivity of the surviving lower bound.
The constant six is valid as soon as the quadratic correction is at most η. -/
theorem step_factor {η D : ℝ} (he : 0 ≤ 1-5*η) (hd : 0 < D)
    (hs : (S.card:ℝ)/(8*D^2) ≤ η) :
    1-6*η ≤ (1-5*η) * exp ((if σ then (1:ℝ) else 0)/(2*D) - S.card/(8*D^2)) := by
  have hn : 0 ≤ (if σ then (1:ℝ) else 0)/(2*D) := by split <;> positivity
  have ht : 1-η ≤ exp ((if σ then (1:ℝ) else 0)/(2*D) - S.card/(8*D^2)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  exact le_trans (by nlinarith [sq_nonneg η]) (mul_le_mul_of_nonneg_left ht he)

theorem fine_iteration (j : ℕ) (a B : ℝ) {D η : ℝ} (hd : 0 < D)
    (hη : 0 ≤ η) (he : 6*η ≤ 1/2) (hs : (S.card:ℝ)/(8*D^2) ≤ η)
    (margin : 2*(j:ℝ) ≤ exp (B - 2*j*(6*η)))
    (hbad : ∀ i < j, badMass G S σ i D η (a+((i:ℝ)+1)/D) ≤
      exp (-B) * refMass S σ i D a) :
    exp (-2*j*(6*η))/2 ≤ H G S σ j (exp (a+j/D)) / refMass S σ j D a := by
  let u := fun i : ℕ => H G S σ i (exp (a+i/D)) / refMass S σ i D a
  have hu (i : ℕ) : 0 ≤ u i := by
    apply div_nonneg _ (ref_pos S σ i D a).le
    exact sum_nonneg fun _ _ => by positivity
  have h5 : 0 ≤ 1-5*η := by linarith
  apply layer_half u j (by positivity : 0 ≤ 6*η) he margin
  · simp only [u, Nat.cast_zero,zero_div,add_zero,layer_zero G S σ a D]
    exact div_self (ref_pos S σ 0 D a).ne'
  intro i hi
  rcases le_total (u i) (exp (-B)) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-6*η)
      (sub_nonpos.mpr h)).trans (hu _)
  have hk := normalized_step G S σ i hd h5 a (hbad i hi)
  rw [show u (i+1) = H G S σ (i+1) (exp (a+((i:ℝ)+1)/D)) / refMass S σ (i+1) D a by
    simp only [u,Nat.cast_succ]]
  exact (mul_le_mul_of_nonneg_right (step_factor S σ h5 hd hs) (sub_nonneg.mpr h)).trans hk

end
end Transition
