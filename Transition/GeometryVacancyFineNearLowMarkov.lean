import Transition.SmallActivityBridgeConcentrate
import Transition.GeometryVacancyFineNearSelection
namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local MeasureTheory
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 2000000
variable {V : Type} [Countable V] [Infinite V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
variable {o : V}


open Field.Fine.Refined

def Low (d : ℕ) {n : ℕ} {G : Graph n} (u : State G → ℝ) :=
  ∀ X, L d + 0.75 ≤ fraction d X → u X = 0

theorem low_markov {n : ℕ → ℕ} (hn : ∀ i, 0 < n i)
    (hn' : Tendsto n atTop atTop) (G : ∀ i, Graph (n i))
    (hd : ∀ i, DegreeLE (G i) d) (hT : T.IsTree) (hN : TreePorts T N)
    (proj : ∀ i, Fin (n i) → V → Fin (n i)) (hproj : ∀ i j, Covers N (G i) (proj i j))
    (ho : ∀ i j, proj i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hc : ∀ i X w, (c i X).proj w = proj i ((c i X).proj w o))
    {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) {l : ℝ} (hl : Tendsto z atTop (𝓝 l))
    (u : ∀ i, State (G i) → ℝ)
    (hu : ∀ i, normSq (law (G i) (z i)) (u i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => z i) (u i) / (n i:ℝ)) atTop (𝓝 0))
    
    {κ s : ℝ} {A : ∀ m, Graph m → Prop}
    (hr : Profile62 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)
    (hs : Scale d s) (hd' : 0 < d) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hlo : 1 ≤ l) (hhi : l ≤ 1.05) (hlow : ∀ i, Low d (u i)) :
    SelectMarkov n G T N o z l u c := by
  intro E η hη hE
  let F := fun i (X : State (G i)) => E i X ∧ fraction d X < L d + 0.75
  have hF : ∃ᶠ i in atTop, η ≤ mean (law (G i) (z i))
      (fun X => @ite ℝ (F i X) (Classical.propDecidable _) ((u i X)^2) 0) := by
    refine hE.mono fun i hi => hi.trans_eq ?_
    unfold mean
    apply sum_congr rfl
    intro X _
    by_cases h : fraction d X < L d + 0.75
    · simp only [F,h,and_true]
    simp [F,h,hlow i X (not_lt.mp h)]
  obtain ⟨α,hα,hα'⟩ := extraction_of_frequently_atTop hF
  have ha := hα.tendsto_atTop
  obtain ⟨β,hβ,X,hX,ν,hν,hlim,hG⟩ := select_tree_gibbs (n:=n ∘ α) (fun i => hn (α i))
    (hn'.comp ha) (fun i => G (α i)) (fun i => hd (α i)) hT hN
    (fun i => proj (α i)) (fun i => hproj (α i)) (fun i => ho (α i))
    (fun r => (hbad r).comp ha) (fun i => c (α i)) (fun i => hc (α i))
    (fun i => hz (α i)) (hl.comp ha) (fun i => u (α i)) (fun i => hu (α i)) (he.comp ha)
    (fun i => F (α i)) hη (Eventually.of_forall hα')
  let φ := α ∘ β
  have hφ : StrictMono φ := hα.comp hβ

  refine ⟨φ,hφ,X,fun i => (hX i).1,ν,hν,hlim,hG,?_⟩
  letI := hν
  apply Classical.byContradiction
  intro hnM
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hlo' : 1/(2*(d:ℝ)) ≤ l :=
    ((div_le_one (by linarith only [h₁] : 0 < 2*(d:ℝ))).mpr (by linarith only [h₁])).trans hlo
  obtain ⟨x,hx,hx',_,_,h⟩ := hr V T o hT ht (n ∘ φ) (fun i => G (φ i))
    (hφ.tendsto_atTop.eventually hg)
    (fun i j => decide (j ∈ (X i).val)) (fun i => (c (φ i) (X i)).graph hN) ν hν
    (hlim.weak hN) l hlo' hG hhi hnM s hs
  have h₂ : (d:ℝ)*(ν {ω | ω o = true}).toReal ≤ L d + 0.75 :=
    le_of_tendsto (hlim.occupation (X:=X)) (Eventually.of_forall fun i => (hX i).2.le)
  have h₃ : Real.log x ≤ -1 := by
    rw [Real.log_le_iff_le_exp hx,Real.exp_neg]
    exact hx'.trans ((le_inv_comm₀ (by norm_num : (0:ℝ)<0.15) (Real.exp_pos 1)).mpr
      (by linarith [Real.exp_one_lt_d9]))
  change (d:ℝ)*(ν {ω | ω o = true}).toReal ≤ Real.log d + 0.75 at h₂
  linarith only [(abs_le.mp h).1,Real.log_nonneg hlo,h₂,h₃,hk]

end
end Transition.Empirical
#print axioms Transition.Empirical.low_markov
