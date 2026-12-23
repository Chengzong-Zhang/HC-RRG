import Transition.EmpiricalCoverSelection
import Transition.EmpiricalBandMass
import Transition.RateVanishing
import Transition.RateTreeGeometry

namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local Real
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000

variable {V : Type} [Countable V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
variable {o : V}

theorem tilted_occupation_band {n : ℕ → ℕ} (hn : ∀ i, 0 < n i)
    (hn' : Tendsto n atTop atTop) (G : ∀ i, Graph (n i))
    (hd : ∀ i, DegreeLE (G i) d) (hT : T.IsTree) (hN : TreePorts T N)
    (proj : ∀ i, Fin (n i) → V → Fin (n i)) (hproj : ∀ i j, Covers N (G i) (proj i j))
    (ho : ∀ i j, proj i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hc : ∀ i X w, (c i X).proj w = proj i ((c i X).proj w o))
    (hd₀ : 0 < d) (hL : 100 ≤ L d) {B : ℝ} (ready : RateHighReady d B)
    (hg : ∀ᶠ i in atTop, Event d (n i) (G i))
    {z : ℕ → ℝ} (hz : ∀ i, 1 ≤ z i ∧ z i ≤ B) (u : ∀ i, State (G i) → ℝ)
    (hu : ∀ i, normSq (law (G i) (z i)) (u i) = 1)
    {D : ℝ} (hD : 0 ≤ D) (he : ∀ i, birthEnergy (G i) (fun _ => z i) (u i) ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    let μ (i : ℕ) (X : State (G i)) := law (G i) (z i) X * (u i X)^2
    let f (i : ℕ) (X : State (G i)) := (d:ℝ)*(X.val.card/(n i:ℝ))
    ∀ᶠ i in atTop,
      L d-22*log (L d)-ε < mean (μ i) (f i) ∧
        mean (μ i) (f i) < 2*(z i/(1+z i))*L d+28*log (L d)+ε := by
  intro μ f
  let a := L d-22*log (L d)
  let b (i : ℕ) := 2*(z i/(1+z i))*L d+28*log (L d)
  have hz' (i : ℕ) : 0 < z i := zero_lt_one.trans_le (hz i).1
  have hdp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd₀
  have ha : a ≤ d := by
    have hl := log_le_sub_one_of_pos hdp
    have hll := log_nonneg (show 1 ≤ L d by linarith)
    change log (d:ℝ)-22*log (L d) ≤ d
    linarith only [hl,hll]
  have hb (i : ℕ) : 0 ≤ b i := by
    have hll := log_nonneg (show 1 ≤ L d by linarith)
    have hl₀ : 0 ≤ L d := by linarith
    have hz₀ := hz' i
    unfold b
    positivity
  have hf (i) (X : State (G i)) : 0 ≤ f i X ∧ f i X ≤ d := by
    have hn₀ : 0 < (n i:ℝ) := Nat.cast_pos.mpr (hn i)
    have hc' : (X.val.card:ℝ) ≤ n i := by
      exact_mod_cast (show X.val.card ≤ n i from by simpa only [Fintype.card_fin] using card_le_univ X.val)
    exact ⟨by unfold f; positivity,
      (mul_le_mul_of_nonneg_left ((div_le_one hn₀).mpr hc') hdp.le).trans_eq (mul_one _)⟩
  have hμ (i) : IsProbability (μ i) :=
    ⟨fun X => mul_nonneg (hardCore_pos _ _ (fun _ => hz' i) X).le (sq_nonneg _),hu i⟩
  apply Classical.byContradiction
  intro hfails
  have hfail (k : ℕ) : ∃ i ≥ k, ¬(a-ε < mean (μ i) (f i) ∧ mean (μ i) (f i) < b i+ε) := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact hfails (eventually_atTop.mpr ⟨k,h⟩)
  choose φ hφ hbφ using hfail
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  let E (k : ℕ) (X : State (G (φ k))) := f (φ k) X ≤ a-ε/2 ∨ b (φ k)+ε/2 ≤ f (φ k) X
  have hmass (k : ℕ) : ε/(2*(d:ℝ)) ≤ mean (law (G (φ k)) (z (φ k)))
      (fun X => @ite ℝ (E k X) (Classical.propDecidable _) ((u (φ k) X)^2) 0) := by
    refine (mass_outside_band (hμ _) hdp hε ha (hb _) (hf _) (hbφ k)).trans_eq ?_
    unfold mean μ
    exact sum_congr rfl fun X _ => by
      by_cases h : E k X
      · unfold E at h
        simp only [E,if_pos h,mul_one]
      · unfold E at h
        simp only [E,if_neg h,mul_zero]
  obtain ⟨χ,hχ,X,hX,hres⟩ := select_cover_residuals (o := o) (fun k => hn (φ k)) (hn'.comp ht)
    (fun k => G (φ k)) (fun k => hd (φ k)) hT.1 hN (fun k => proj (φ k))
    (fun k => hproj (φ k)) (fun k => ho (φ k)) (fun r => (hbad r).comp ht)
    (fun k => hz' (φ k)) (fun k => u (φ k)) (fun k => hu (φ k)) hD
    (fun k => he (φ k)) E (by positivity : 0 < ε/(2*(d:ℝ))) (Eventually.of_forall hmass)
  obtain ⟨w⟩ := hN.forward
  let α := φ ∘ χ
  have hα : Tendsto α atTop atTop := ht.comp hχ.tendsto_atTop
  have hband := eventual_of_vanishing (X := X) (c := fun k => c (α k) (X k))
    (treeShape_of_isAcyclic hN w hT.2) hd₀ hL ready (fun k => hz (α k))
    (hα.eventually hg) (fun k => proj (α k)) (fun k => hc (α k) (X k)) hres
    (show 0 < ε/2 by positivity)
  obtain ⟨k,hk⟩ := hband.exists
  rcases hX k with hlo|hhi
  · exact (not_le_of_gt hk.1) hlo
  · exact (not_le_of_gt hk.2) hhi

end
end Transition.Empirical

#print axioms Transition.Empirical.tilted_occupation_band
