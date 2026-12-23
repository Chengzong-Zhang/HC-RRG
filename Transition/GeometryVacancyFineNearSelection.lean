import Transition.GeometryVacancyFineNearModeRange
import Transition.EmpiricalTiltBandWhp
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}


def fraction {n : ℕ} {G : Graph n} (d : ℕ) (X : State G) :=
  (d:ℝ)*(X.val.card/(n:ℝ))

def eligible (d : ℕ) (s t δ y : ℝ) := y ≤ L d ∨ profileWitness d s t δ y

structure Sample (d : ℕ) (G : ∀ k, Graph (n k)) (b : ℕ → ℝ) (t : ℝ)
    (u : ∀ k, State (G k) → ℝ) (D : ℝ) : Prop where
  positive : ∀ k, 0 < n k
  large : Tendsto n atTop atTop
  regular : ∀ k i, ((G k).neighborSet i).ncard = d
  localTree : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)
  good : ∀ᶠ k in atTop, Refined.Event d (n k) (G k)
  limit : Tendsto b atTop (𝓝 t)
  norm : ∀ k, normSq (Transition.law (G k) (exp (b k))) (u k) = 1
  bound : 0 ≤ D
  energy : ∀ k, birthEnergy (G k) (fun _ => exp (b k)) (u k) ≤ D

theorem selected (q : Degree d) (r : Regime d) (hs : Scale d s)
    (hl : 0 ≤ t) (hu : t ≤ B) (hr : rangeChoice d B δ)
    (w : Sample d G b t u D) (E : ∀ k, State (G k) → Prop)
    {η : ℝ} (hη : 0 < η)
    (hE : ∀ᶠ k in atTop, η ≤ mean (Transition.law (G k) (exp (b k)))
      (fun X => if E k X then (u k X)^2 else 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (X : ∀ k, State (G (φ k))) (y : ℝ),
      (∀ k, E (φ k) (X k)) ∧ Tendsto (fun k => fraction d (X k)) atTop (𝓝 y) ∧
      eligible d s t δ y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.pos.ne'
  choose ports hp using fun k => regular_tree_ports (G := G k) q.pos (w.regular k)
  choose a ha using fun k => show ∃ a : Forward (ports k), True from
    let ⟨a⟩ := (hp k).forward
    ⟨a,trivial⟩
  let N := Address.neighbor (q := j)
  have hN : TreePorts (Address.tree j) N :=
    ⟨Address.neighbor_adj,Address.neighbor_injective, Address.neighbor_onto⟩
  obtain ⟨φ,hφ,X,hX,hres⟩ := select_cover_residuals (o:=Address.root) w.positive w.large G
    (fun k i => (w.regular k i).le) (Address.isTree j).1 hN
    (fun k => Address.project (a k)) (fun k => Address.project_cover (hp k) (a k))
    (fun _ _ => rfl) w.localTree (fun k => exp_pos (b k)) u w.norm w.bound w.energy E hη hE
  let c := fun k => Address.randomCover (hp (φ k)) (a (φ k)) (w.positive (φ k))
    (fun i => decide (i ∈ (X k).val))
  obtain ⟨ψ,hψ,ν,hν,hspin⟩ := spin_cylinder_subsequence (V:=Address j)
    (fun k => (c k).spinLaw) (fun k => inferInstance)
  letI := hν
  let α := φ ∘ ψ
  have hα : StrictMono α := hφ.comp hψ
  have hc : CoverLimit (G':=fun k => G (α k)) (n':=n ∘ α)
      (s':=fun k i => decide (i ∈ (X (ψ k)).val)) N Address.root (fun k => c (ψ k)) ν id :=
    CoverLimit.of_spinLaw hspin
  obtain ⟨f⟩ := hN.forward
  have ht := treeShape_of_isAcyclic hN f (Address.isTree j).2
  have hcy : CylinderSite N ν (exp t) := by
    refine CylinderSite.of_cover_residual hc (w.limit.rexp.comp hα.tendsto_atTop) (exp_nonneg _) ?_
    intro i S x
    refine ((hres i S x).comp hψ.tendsto_atTop).congr (fun k => ?_)
    exact ((c (ψ k)).root_average (Address.project (a (α k))) (fun _ => rfl)
      (fun p => atom x p - resample N (exp (b (α k))) i (atom x) p)).symm
  have hG := (hcy.single (exp_nonneg _)).gibbs ht (exp_nonneg _)
  refine ⟨α,hα,fun k => X (ψ k),_,fun k => hX (ψ k),hc.occupation (X:=fun k => X (ψ k)),?_⟩
  exact (mode_limit q r hs ht hc hG (hα.tendsto_atTop.eventually w.good) hl hu hr).imp_left
    (homogeneous_ceiling q (exp_pos _) (hr.bound hu))

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.selected
