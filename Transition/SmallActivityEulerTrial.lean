import Transition.EntropyMinimizerEuler
import Transition.SmallActivityRegular

namespace Transition.Relative
open Classical P8Hardcore Finset
noncomputable section

private theorem phiEnt_const {S : Type} [Fintype S] {μ : S → ℝ}
    (hm : ∑ X, μ X = 1) (r : ℝ) : phiEnt μ (fun _ => r) = 0 := by
  simp only [phiEnt,mean,← sum_mul,hm,one_mul,sub_self]

/-- A failing log-Sobolev trial produces the actual Euler data used
by the smoothing and truncation estimates. -/
theorem euler_of_failed_bound {n d : ℕ} [Nonempty (Fin n)] (G : Graph n)
    (hd : 0 < d) (hdeg : Local.DegreeLE G d)
    {z γ a : ℝ} (hz : 1/(2*(d:ℝ)) ≤ z) (hz' : z ≤ 1.05)
    (hγ : 0 < γ) (ha : 0 ≤ a) (haγ : 16*a < γ)
    (hgap : ∀ f, γ*variance (law G z) f ≤ birthEnergy G (fun _ => z) f)
    (hfail : ∃ g : State G → ℝ, birthEnergy G (fun _ => z) g < a*entropySq G z g) :
    ∃ (α : ℝ) (f t : State G → ℝ), α ≤ a ∧ Euler G f t d z α := by
  have hp : 0 < z := (by positivity : 0 < 1/(2*(d:ℝ))).trans_le hz
  obtain ⟨f,hfn,hEnt,hopt,_,hEuler⟩ :=
    entropy_minimizer_of_failed_bound G hp hγ ha haγ hgap hfail
  let D := birthEnergy G (fun _ => z)
  let α := D f/entropySq G z f
  have hD₀ := birthEnergy_nonneg G (fun _ => z) (fun _ => hp) f
  have hD : 0 < D f := by
    by_contra! hn
    have hv : variance (law G z) f ≤ 0 :=
      nonpos_of_mul_nonpos_right ((hgap f).trans hn) hγ
    have hf (X : State G) : f X = mean (law G z) f := by
      have hw := (single_le_sum (f := fun Y : State G =>
        law G z Y*(f Y-mean (law G z) f)^2)
        (fun Y _ => mul_nonneg (hardCore_pos G _ (fun _ => hp) Y).le (sq_nonneg _))
        (mem_univ X)).trans hv
      by_contra hne
      exact (not_lt_of_ge hw) (mul_pos (hardCore_pos G _ (fun _ => hp) X)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    have hpos : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
    letI : NeZero n := ⟨hpos.ne'⟩
    have hμ := Relaxed.probability_law G hp
    have heq : (fun X => (f X)^2) = fun _ => (mean (law G z) f)^2 := by
      funext X
      rw [hf X]
    change 0 < phiEnt (law G z) (fun X => (f X)^2) at hEnt
    rw [heq,phiEnt_const hμ.2] at hEnt
    exact (lt_irrefl 0) hEnt
  exact ⟨α,f,fun X => α*Real.log (f X^2),hopt,
    hdeg,hz,hz',div_nonneg hD₀ hEnt.le,hfn,hD,fun X => ⟨(hEuler X).1,(hEuler X).2,rfl⟩⟩

end
end Transition.Relative

#print axioms Transition.Relative.euler_of_failed_bound
