import Transition.EmpiricalCoverSelection

namespace Transition.Empirical
noncomputable section
open Classical Finset P8Hardcore Real Filter Local Part
open scoped Topology
set_option maxHeartbeats 1200000

/-- With the Young parameter free, D=o(n) suffices for the diagonal selection. -/
theorem tilted_gibbs_residual_free {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {z : ℝ} (hz : 0 < z) (ψ : V → State G → ℝ)
    (F : State G → ℝ) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hψ : ∀ i x, |ψ i x| ≤ M)
    (hF : normSq (hardCore G (fun _ => z)) F = 1)
    (r : ℕ)
    (hlocal : ∀ i x y, 0 < siteKernel G (fun _ => z) i x y →
      ∃ J : Finset V, J.card ≤ r ∧ ∀ j ∉ J,
        residual (siteKernel G (fun _ => z)) ψ j x =
          residual (siteKernel G (fun _ => z)) ψ j y) :
    mean (hardCore G (fun _ => z))
      (fun x => F x^2 * (averageResidual (siteKernel G (fun _ => z)) ψ x)^2) ≤
      8*M^2*(birthEnergy G (fun _ => z) F/Fintype.card V/t + t) + 8*M^2*r/Fintype.card V := by
  let K := siteKernel G (fun _ => z)
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card V)
  have ha := bounded_test_residual G hz ψ hψ
  have ha' (x : State G) : |averageResidual K ψ x| ≤ 2*M := by
    unfold averageResidual
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
    apply (div_le_iff₀ hn).mpr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
      (sum_le_sum fun i (_ : i ∈ (univ : Finset V)) => ha i x)
  have hchange (i : V) (x y : State G) (hxy : 0 < K i x y) :
      |averageResidual K ψ x-averageResidual K ψ y| ≤ 4*M*r/n := by
    obtain ⟨J,hJ,hjl⟩ := hlocal i x y hxy
    have hh := average_residual_change ha J hjl
    calc
      _ ≤ 2*(2*M)*(r:ℝ)/n := hh.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ)
          (show 0 ≤ 2*(2*M) by positivity)) hn.le)
      _ = _ := by ring
  have h := hardCore_tilt_residual_bound G hz ψ F
    (B:=2*M) (M:=2*M) (D:=4*M*r/n) (t:=t)
    (by positivity) (by positivity) ht ha ha' hchange
  rw [hF,mul_one] at h
  have hb : 2*birthEnergy G (fun _ => z) F/(1+z) ≤ 2*birthEnergy G (fun _ => z) F :=
    div_le_self (mul_nonneg (by norm_num) (birthEnergy_nonneg G _ (fun _ => hz) _))
      (le_add_of_nonneg_right hz.le)
  refine h.trans ((add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2*M*(2*M)/t))) hn.le) le_rfl).trans_eq ?_)
  unfold n
  ring

attribute [local instance high] Small.stateFintype
variable {n : ℕ} (G : Graph n)

theorem tilted_ball_residual_free [Nonempty (Fin n)] {d r k : ℕ} {z M t : ℝ}
    (hz : 0 < z) (hd : DegreeLE G d) (hM : 0 ≤ M) (ht : 0 < t)
    (ψ : Fin n → Fin n → State G → ℝ) (hloc : ∀ j, IsLocalTest G k (fun i => ψ i j))
    (hψ : ∀ i j X, |ψ i j X| ≤ M)
    (F : State G → ℝ) (hF : normSq (law G z) F = 1) :
    let K := siteKernel G (fun _ => z)
    let M' := ((d+1)^r:ℕ)*M
    mean (law G z) (fun X => F X^2 *
      (((∑ i : Fin n, ∑ j ∈ ball G r i, residual K (ψ i) j X) / n)^2)) ≤
    8*M'^2*(birthEnergy G (fun _ => z) F/n/t+t) + 8*M'^2*((d+1)^(max (r+k) 1):ℕ)/n := by
  intro K M'
  have hs := tilted_gibbs_residual_free G hz (rerootTest G r ψ) F
    (show 0 ≤ M' from mul_nonneg (Nat.cast_nonneg _) hM) ht
    (rerootTest_bound G hd hM ψ hψ) hF _
    (hardCore_residual_locality G hz hd (rerootTest_local G hloc))
  simpa only [Fintype.card_fin,reroot_residual] using hs

end
end Transition.Empirical

#print axioms Transition.Empirical.tilted_ball_residual_free