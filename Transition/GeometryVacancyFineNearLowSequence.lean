import Transition.GeometryVacancyFineNearLocalized
import Transition.GeometryVacancyFieldSection
import Transition.Scales
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1700000
open Spread Local Band Empirical MeasureTheory Bridge
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {κ s b : ℝ} {A : ∀ m, Graph m → Prop}

open Real Field.Fine.Refined
attribute [local instance high] Small.stateFintype
variable {ε : ℝ} {x : ℕ → ℝ} {f : ∀ i, State (G i) → ℝ}


theorem low_impossible (hd : 3 ≤ d) (hne : ¬BadLimit d) (hr : Profile62 d κ A)
    (hs : Scale d s) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hreg : ∀ i j, ((G i).neighborSet j).ncard = d)
    (hg : ∀ᶠ i in atTop, A (n i) (G i) ∧ (DegreeLE (G i) d → Lower (G i) (WeakSpectral.cost d)))
    (hh : RandomMark.Hosts n G)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ log 1.05)
    (hnorm : ∀ i, normSq (Transition.law (G i) (exp (x i))) (f i) = 1)
    (heig : ∀ i X, step (heatBath (G i) (exp (x i))) (f i) X =
      (1-gap (G i) (exp (x i)))*f i X)
    (hgap : Tendsto (fun i => clockScale (V:=Fin (n i)) (x i)*gap (G i) (exp (x i)))
      atTop (𝓝 0))
    (htiny : ∀ i, clockScale (V:=Fin (n i)) (x i)*gap (G i) (exp (x i)) ≤ 1)
    (hε : 0 < ε) (hw : ∀ i, ε < weight (G i) (x i) (gradientEnvelope (G i) (x i) (f i))
      (fun X => fraction d X < L d+0.25)) : False := by
  let v := fun i => exp (x i)
  have hv (i) : 1 ≤ v i ∧ v i ≤ 1.05 :=
    ⟨one_le_exp_iff.mpr (hx i).1,(exp_le_exp.mpr (hx i).2).trans_eq (exp_log (by norm_num))⟩
  have hdeg (i) : DegreeLE (G i) d := fun j => (hreg i j).le
  choose g hl he hK hlow using fun i =>
    unit_low_rate (G i) (hn i) (hdeg i) (hv i).2 (hnorm i) (heig i)
      le_rfl (htiny i) hε (hw i)
  have hsize : Tendsto (fun i => (n i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn').inv_tendsto_atTop
  have ht := hgap.add (((rate_zero d ε).comp hn').sub hsize)
  simp only [Function.comp_def,lowRate,add_sub_cancel_left,sub_zero,add_zero] at ht
  have hunit : Closing.UnitAngular n G v g := by
    apply unit_of_small_K (d:=d) hn' (Eventually.of_forall fun i =>
      ⟨hdeg i,exp_pos _,(hv i).2⟩)
    filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with i hi
    exact ⟨hl i,he i,(hK i).trans hi⟩
  obtain ⟨c,hc,hu⟩ := high_compact hd hne hr hs hk hn hn' hreg hg hh hbad hv hunit hlow
  obtain ⟨i,hi,hi'⟩ := (hu.and (ht.eventually (gt_mem_nhds hc))).exists
  exact not_le.mpr hi' (hi.trans (hK i))


theorem low_rare (hd : 3 ≤ d) (hne : ¬BadLimit d) (hr : Profile62 d κ A)
    (hs : Scale d s) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hreg : ∀ i j, ((G i).neighborSet j).ncard = d)
    (hg : ∀ᶠ i in atTop, A (n i) (G i) ∧ (DegreeLE (G i) d → Lower (G i) (WeakSpectral.cost d)))
    (hh : RandomMark.Hosts n G)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ log 1.05)
    (hnorm : ∀ i, normSq (Transition.law (G i) (exp (x i))) (f i) = 1)
    (heig : ∀ i X, step (heatBath (G i) (exp (x i))) (f i) X =
      (1-gap (G i) (exp (x i)))*f i X)
    (hgap : Tendsto (fun i => clockScale (V:=Fin (n i)) (x i)*gap (G i) (exp (x i)))
      atTop (𝓝 0)) :
    rare d G x (fun i => gradientEnvelope (G i) (x i) (f i)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    refine Eventually.of_forall fun i => hb.trans_le ?_
    unfold Field.Fine.Refined.weight mean
    apply sum_nonneg
    intro X _
    exact mul_nonneg (hardCore_pos _ _ (fun _ => exp_pos _) X).le
      (by dsimp only; split <;> positivity)
  intro b hb
  apply Classical.byContradiction
  intro h
  have hf : ∃ᶠ i in atTop, ¬ weight (G i) (x i) (gradientEnvelope (G i) (x i) (f i))
      (fun X => fraction d X < L d+0.25) < b := by simpa only [Filter.Frequently,not_not] using h
  have hfail := hf.and_eventually (hgap.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hfail
  have ht := hφ.tendsto_atTop
  refine low_impossible (n:=n ∘ φ) (G:=fun i => G (φ i)) (x:=x ∘ φ) (f:=fun i => f (φ i))
    hd hne hr hs hk (fun i => hn _) (hn'.comp ht) (fun i => hreg _) (ht.eventually hg) ?_
    (fun r => (hbad r).comp ht) (fun i => hx _) (fun i => hnorm _) (fun i => heig _)
    (hgap.comp ht) (fun i => (hφ' i).2) (half_pos hb)
    (fun i => (half_lt_self hb).trans_le (not_lt.mp (hφ' i).1))
  intro r η hη
  obtain ⟨ρ,hρ,hsp⟩ := hh r η hη
  exact ⟨ρ,hρ,ht.eventually hsp⟩

end
end Transition.Table
#print axioms Transition.Table.low_rare
