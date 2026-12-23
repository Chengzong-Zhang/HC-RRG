import HC_RRGHeatBathFacts

namespace HC_RRG
open Classical Finset P8Hardcore Transition
noncomputable section

-- All Fintype structures on a given type have the same enumeration.
theorem kernel_fintype_transport {S : Type} (a b : Fintype S) (P : S → S → ℝ)
    (h : @IsKernel S a P) : @IsKernel S b P := by
  have he : a = b := Subsingleton.elim _ _
  subst b
  exact h

theorem evolve_fintype_transport {S : Type} (a b : Fintype S)
    (P : S → S → ℝ) (w : S → ℝ) (h : @evolve S a P w = w) :
    @evolve S b P w = w := by
  have he : a = b := Subsingleton.elim _ _
  subst b
  exact h

-- Specialize without asking the elaborator to unfold either finite enumeration.
theorem fin_heat_kernel {n : ℕ} (G : Graph n) [Nonempty (Fin n)] {z : ℝ}
    (hz : 0 < z) : IsKernel (heatBath G z) := by
  have h := literal_heat_kernel G hz
  exact kernel_fintype_transport _ _ _ h

theorem fin_heat_stationary {n : ℕ} (G : Graph n) [Nonempty (Fin n)] {z : ℝ}
    (hz : 0 < z) : evolve (heatBath G z) (literalMass G z) = literalMass G z := by
  have h := literal_heat_stationary G hz
  exact evolve_fintype_transport _ _ _ _ h

end
end HC_RRG
#print axioms HC_RRG.fin_heat_kernel
#print axioms HC_RRG.fin_heat_stationary
