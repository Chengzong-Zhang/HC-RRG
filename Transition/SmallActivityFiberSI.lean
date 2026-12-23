import Transition.SmallActivityFiberReveal
import Transition.SmallActivityEntropic
namespace Transition.Local
open P8Hardcore Finset Real
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {c : ℝ} (G : Graph n) (μ : State G → ℝ)

theorem zero_entropy {S : Type} [Fintype S] {ν f : S → ℝ} (hp : IsProbability ν)
    (hf : ∀ x, 0 ≤ f x) (hm : mean ν f = 0) : phiEnt ν f = 0 := by
  have he (x : S) : ν x * f x = 0 := le_antisymm
    ((single_le_sum (f:=fun y => ν y * f y) (fun y _ => mul_nonneg (hp.1 y) (hf y))
      (mem_univ x)).trans_eq hm) (mul_nonneg (hp.1 x) (hf x))
  rw [phiEnt,hm]
  simp only [mean,← mul_assoc,he,zero_mul,sum_const_zero,sub_self]

theorem cond_nonneg (hμ : ∀ X, 0 < μ X) (f : State G → ℝ)
    (B : Finset (Fin n)) (X : State G) : 0 ≤ condSq G μ f B X := by
  rw [← fiber_cond]
  exact sum_nonneg fun Y _ => mul_nonneg ((fiber_kernel G μ B hμ).1 X Y) (sq_nonneg _)

theorem cond_pair (hμ : ∀ X, 0 < μ X) (f : State G → ℝ)
    {A B : Finset (Fin n)} (ha : A ⊆ B) (X : State G) :
    mean (fiberK G μ B X) (fun Y => (f Y)^2 * condSq G μ f A Y) =
      normSq (fiberK G μ B X) (condSq G μ f A) := by
  have eq : step (fiberK G μ A) (fun Y => (f Y)^2 * condSq G μ f A Y) =
      fun Y => (condSq G μ f A Y)^2 := by
    funext Y
    conv_rhs => rw [pow_two]
    conv_rhs =>
      lhs
      rw [← fiber_cond G μ A f]
    rw [step,step,sum_mul]
    apply sum_congr rfl
    intro Z _
    by_cases hz : Z ∈ extFiber G A Y
    · have hh : extFiber G A Z = extFiber G A Y := by
        simp only [extFiber,(mem_filter.mp hz).2]
      simp only [condSq,hh,mul_assoc]
    · have h0 : fiberK G μ A Y Z = 0 := by rw [fiberK,if_neg hz]
      rw [h0,zero_mul,zero_mul,zero_mul]
  rw [← mean_step (fiber_kernel G μ A hμ) (fiber_restrict G μ B X ha),eq]
  rfl

/-- The spectral estimate is tested along a bounded tilt by a sum of
one-spin observables inside each exterior fiber. -/
def FiberTilt (c : ℝ) : Prop :=
  ∀ (B : Finset (Fin n)) (X : State G) (f : State G → ℝ),
    let ν := fiberK G μ B X
    let m := mean ν (fun Y => (f Y)^2)
    let g := fun i => condSq G μ f (B.erase i)
    let Y := signal B g c m
    0 < m → ∀ t ∈ Set.Icc (0:ℝ) 1, variance (tiltedLaw ν Y t) Y ≤
      (∑ i ∈ B, variance ν (g i)) / (c*m^2)

theorem fiber_si (hμ : ∀ X, 0 < μ X) (hc : 0 < c) (hv : FiberTilt G μ c) :
    FiberReveal G μ (2*c) := by
  intro B X f
  let ν := fiberK G μ B X
  let u (Y) := (f Y)^2
  let g (i) := condSq G μ f (B.erase i)
  have hk := fiber_kernel G μ B hμ
  have hp : IsProbability ν := ⟨hk.1 X,hk.2 X⟩
  have hu (Y) : 0 ≤ u Y := sq_nonneg _
  have hg (i) (Y) : 0 ≤ g i Y := cond_nonneg G μ hμ f _ _
  have he (i) : mean ν (g i) = mean ν u := by
    rw [show g i = step (fiberK G μ (B.erase i)) u from (fiber_cond G μ _ f).symm]
    exact mean_step (fiber_kernel G μ _ hμ) (fiber_restrict G μ B X (erase_subset i B)) u
  have hm : 0 ≤ mean ν u := sum_nonneg fun Y _ => mul_nonneg (hp.1 Y) (hu Y)
  change (∑ i ∈ B, phiEnt ν (g i)) ≤ 2*c * phiEnt ν u
  rcases hm.eq_or_lt with hm|hm
  · have hz (i) : phiEnt ν (g i) = 0 := zero_entropy hp (hg i) ((he i).trans hm.symm)
    simp only [hz,zero_entropy hp hu hm.symm,sum_const_zero,mul_zero,le_refl]
  exact entropic_independence B g hp hu hm (fun i _ => hg i) (fun i _ => he i)
    (fun i _ => cond_pair G μ hμ f (erase_subset i B) X) hc (hv B X f hm)

theorem block_of_tilt
    (h : ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, ∀ G : Graph n, DegreeLE G d →
      (∃ i j, (G.deleteEdges {s(i,j)}).IsAcyclic) →
      ∀ u : Fin n → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) → FiberTilt G (hardCore G u) c) :
    BlockInput := by
  apply block_of_fibers
  intro d hd a ha ha'
  obtain ⟨C,hC,hh⟩ := h d hd a ha ha'
  refine ⟨2*C,by positivity,?_⟩
  intro m H hdeg hcyc u hu
  exact fiber_si H _ (hardCore_pos H u (fun i => ha.trans_le (hu i).1)) hC
    (hh m H hdeg hcyc u hu)

end
end Transition.Local
#print axioms Transition.Local.block_of_tilt
