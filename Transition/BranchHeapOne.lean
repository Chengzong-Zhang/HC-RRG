import Transition.BranchHeapProduct
import Transition.BranchHeapEnergy
import Transition.SmallActivityBridgeFamilyOn
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}

variable {e : Fin b → ℕ → ℕ} {g : Ω → ℝ} 



def node (x : Branch) (v : Option ℕ) : Bool := v.elim x.1 x.2
def childNode (v : Option ℕ) (j : Fin b) : Option ℕ :=
  some (v.elim j.val (fun n => b*(n+1)+j.val))
def birthAllowed (b : ℕ) (v : Option ℕ) : Set Branch :=
  {x | node x v = false ∧ (∀ u, ∀ j : Fin b, childNode u j = v → node x u = false) ∧
    ∀ j : Fin b, node x (childNode v j) = false}
def birthAt (v : Option ℕ) (x : Branch) : Branch :=
  (if none = v then true else x.1,fun u => if some u = v then true else x.2 u)

def branchEnergy (b : ℕ) (l : ℝ) (ρ : Measure Branch) (F : Branch → ℝ) :=
  ∑' v : Option ℕ, ENNReal.ofReal l *
    ∫⁻ x in birthAllowed b v, ENNReal.ofReal ((F (birthAt v x)-F x)^2) ∂ρ

theorem birth_preimage (i : Fin b) (v : Option ℕ) :
    (fun x : Forest b => x i) ⁻¹' birthAllowed b v = openAt (i,v) := by
  ext x
  simp [birthAllowed,openAt,Site,Prod.forall,bit,off,node,childNode]
  intro _ _
  constructor
  · rintro h _ u j rfl
    exact h u j
  exact fun h u j => h i u j rfl

theorem birth_meas (i : Fin b) (v : Option ℕ) : MeasurableSet (birthAllowed b v) := by
  let D := fun x : Branch => fun _ : Fin b => x
  have hd : Measurable D := measurable_pi_lambda _ fun _ => measurable_id
  have he : D ⁻¹' openAt (i,v) = birthAllowed b v := by rw [← birth_preimage]; rfl
  rw [← he]
  exact hd (openAt_meas _)

theorem birthAt_meas (v : Option ℕ) : Measurable (birthAt v) := by
  refine Measurable.prodMk ?_ (measurable_pi_lambda _ fun u => ?_)
  · by_cases h : none = v
    · simp only [if_pos h]; exact measurable_const
    simp only [if_neg h]; exact measurable_fst
  by_cases h : some u = v
  · simp only [if_pos h]; exact measurable_const
  simp only [if_neg h]; exact (measurable_pi_apply u).comp measurable_snd

theorem one_energy (ν : Measure (Forest b)) (l : ℝ) (i : Fin b)
    {F : Branch → ℝ} (hF : Measurable F) :
    forestEnergy b l ν (fun x => F (x i)) =
      branchEnergy b l (ν.map (fun x => x i)) F := by
  unfold forestEnergy Site branchEnergy
  rw [ENNReal.tsum_prod',tsum_fintype,sum_eq_single i]
  · refine tsum_congr fun v => ?_
    let G := fun x => ENNReal.ofReal ((F (birthAt v x)-F x)^2)
    have hG : Measurable G := (((hF.comp (birthAt_meas v)).sub hF).pow_const 2).ennreal_ofReal
    have hp : Measurable (fun x : Forest b => x i) := measurable_pi_apply i
    rw [Measure.restrict_map hp (birth_meas i v),lintegral_map hG hp,birth_preimage]
    have he (x : Forest b) : insertAt (i,v) x i = birthAt v (x i) := by simp [insertAt,birthAt]
    simp only [he,G]
  · intro j _ hji
    have he (x : Forest b) (u : Option ℕ) : insertAt (j,u) x i = x i := by
      simp [insertAt,Ne.symm hji]
    simp [he]
  simp

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.one_energy
