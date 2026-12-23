import Transition.EmpiricalCoverResidual

namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Part Local
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 1500000

variable {V : Type} {d n : ℕ} {T : SimpleGraph V} {G : Graph n}
variable {N : V → Fin d → V} {o v : V} {π : Fin n → V → Fin n}

def badRootFraction (G : Graph n) (r : ℕ) : ℝ :=
  ((univ.filter (fun i => ¬ goodRoot G r i)).card : ℝ)/n

def averageCoverResidual (N : V → Fin d → V) (π : Fin n → V → Fin n) (v : V)
    (z : ℝ) (S : Finset V) (F : (↑S → Bool) → ℝ) (X : State G) :=
  (∑ i, coverResidual N π v z S F X i)/n

theorem tilted_cover_residual_energy [Nonempty (Fin n)]
    (hN : TreePorts T N) (hπ : ∀ i, Covers N G (π i)) (ho : ∀ i, π i o = i)
    {r : ℕ} {S : Finset V} (hv : ∃ p : T.Walk o v, p.length ≤ r)
    (hS : ∀ w ∈ S, ∃ p : T.Walk o w, p.length ≤ r)
    {z : ℝ} (hz : 0 < z) (hd : DegreeLE G d) (F : (↑S → Bool) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (u : State G → ℝ) (hu : normSq (law G z) u = 1)
    (he : birthEnergy G (fun _ => z) u ≤ D) :
    let M : ℝ := ((d+1)^r:ℕ)
    mean (law G z) (fun X => (u X)^2 * (averageCoverResidual N π v z S F X)^2) ≤
      2*(8*M^2*(D+1)/Real.sqrt n + 8*M^2*((d+1)^(max (r+r) 1):ℕ)/n) +
        2*(badRootFraction G r)^2 := by
  intro M
  let K := siteKernel G (fun _ => z)
  let ψ := liftedTest (G := G) π v r S F
  let a := averageCoverResidual (G := G) N π v z S F
  let b (X : State G) := (∑ i : Fin n, ∑ j ∈ ball G r i, residual K (ψ i) j X)/n
  let e := badRootFraction G r
  have hdiff (X : State G) : |a X-b X| ≤ e := by
    have hb : b X = (∑ i, if goodRoot G r i then coverResidual N π v z S F X i else 0)/n := by
      unfold b
      exact congrArg (· / (n:ℝ)) (sum_congr rfl
        (fun i _ => coverResidual_sum_good hN hπ ho hv hS hz F X i))
    rw [hb, show a X = (∑ i, coverResidual N π v z S F X i)/n from rfl,
      ← sub_div,abs_div,show |(n:ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n),← sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hcard : ((univ.filter (fun i => ¬ goodRoot G r i)).card : ℝ) =
        ∑ i, if ¬ goodRoot G r i then 1 else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    apply sum_le_sum
    intro i _
    by_cases hi : goodRoot G r i
    · simp [hi]
    · simpa [hi] using coverResidual_abs_le (N := N) (π := π) (v := v) hz F hF X i
  have hsquare (X : State G) : (a X)^2 ≤ 2*(b X)^2 + 2*e^2 := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hdiff X)
    nlinarith only [sq_nonneg (b X-(a X-b X)),
      mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ e+(a X-b X))]
  have ht := tilted_ball_residual G (r := r) (k := r) hz hd zero_le_one hD ψ
    (liftedTest_local hN hπ ho hS F) (liftedTest_bound F hF) u hu he
  simp only [mul_one] at ht
  have hcomp : mean (law G z) (fun X => (u X)^2 * (a X)^2) ≤
      2*mean (law G z) (fun X => (u X)^2 * (b X)^2) + 2*e^2 := by
    calc
      _ ≤ mean (law G z) (fun X => (u X)^2 * (2*(b X)^2 + 2*e^2)) := by
        unfold mean
        exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsquare X) (sq_nonneg _))
          (hardCore_pos G _ (fun _ => hz) X).le
      _ = _ := by
        have hsum : (∑ X, law G z X * (u X)^2) = 1 := hu
        unfold mean
        calc
          _ = ∑ X, (2*(law G z X*((u X)^2*(b X)^2)) + (law G z X*(u X)^2)*(2*e^2)) :=
            sum_congr rfl (fun X _ => by ring)
          _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,hsum,one_mul]
  exact hcomp.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht (by norm_num)) _)

end
end Transition.Empirical

#print axioms Transition.Empirical.tilted_cover_residual_energy
