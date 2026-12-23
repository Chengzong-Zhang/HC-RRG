import Transition.GeometryVacancyFineNearRegular
import Transition.GeometryVacancyFineNearLowUnit
import Transition.GeometryVacancyFineNearGradient
import Transition.EmpiricalSparseSequences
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
variable {ε : ℝ}

theorem high_compact (hd : 3 ≤ d) (hne : ¬BadLimit d) (hr : Profile62 d κ A)
    (hs : Scale d s) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hreg : ∀ i j, ((G i).neighborSet j).ncard = d)
    (hg : ∀ᶠ i in atTop, A (n i) (G i) ∧ (DegreeLE (G i) d → Lower (G i) (WeakSpectral.cost d)))
    (hh : RandomMark.Hosts n G)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 1.05)
    (hg₀ : Closing.UnitAngular n G v g)
    (hlow : ∀ i, Low d (angularRad G v g i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ K (G i) (RandomMark.uniform n v i) (g i) := by
  obtain ⟨V,hV,hI,T,N,o,proj,ht,hN,hrg,hproj,ho⟩ := tree_for_hosts hd hreg
  letI := hV
  letI := hI
  have hdeg (i) : DegreeLE (G i) d := fun j => (hreg i j).le
  have hu := root_uniform ho
  have hp := root_probability hn
  have hG := hg.mono fun i hi => hi.2 (hdeg i)
  rcases compact_or_high hd hn hn' hdeg ht hN hu hp hproj hbad hh hG hr
    (hg.mono fun _ hi => hi.1) hrg hs hk hv hg₀ hlow with h|⟨B,y,ν,hw,f,ψ,hψ,hν⟩
  · exact h
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 1/(2*(d:ℝ)) ≤ 1 :=
    (div_le_one (by linarith only [hd'] : 0 < 2*(d:ℝ))).mpr (by linarith)
  exact False.elim (hne ⟨V,hV,hI,T,N,o,ν,B,y,ht,hN,hrg,hw.toCounterexample,
    ha.trans hw.activity.1,hw.activity.2,hw.gibbs,hw.markov,n,G,v,proj,f,angularRad G v g,ψ,
    hn,hn',hreg,fun i => ⟨ha.trans (hv i).1,(hv i).2⟩,hG,hbad,hproj,ho,hu,hp,hψ,hν⟩)

theorem high_no_failure (hd : 3 ≤ d) (hne : ¬BadLimit d) (hr : Profile62 d κ A)
    (hs : Scale d s) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hreg : ∀ i j, ((G i).neighborSet j).ncard = d)
    (hg : ∀ᶠ i in atTop, A (n i) (G i) ∧ (DegreeLE (G i) d → Lower (G i) (WeakSpectral.cost d)))
    (hh : RandomMark.Hosts n G)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hε : 0 < ε) (hf : ∀ i, ¬lowEvent d ε (n i) (G i)) : False := by
  have hf' (i : ℕ) := hf i
  unfold lowEvent at hf'
  push_neg at hf'
  choose x hx hx' f hmode hw using hf'
  let v := fun i => exp (x i)
  have hv (i) : 1 ≤ v i ∧ v i ≤ 1.05 :=
    ⟨one_le_exp_iff.mpr (hx i).le,(exp_le_exp.mpr (hx' i)).trans_eq (exp_log (by norm_num))⟩
  have hdeg (i) : DegreeLE (G i) d := fun j => (hreg i j).le
  choose g hl he hK hlow using fun i =>
    unit_low (G i) (hn i) (hdeg i) (hv i).2 (hmode i) hε (hw i)
  have ht := (rate_zero d ε).comp hn'
  have hunit : Closing.UnitAngular n G v g := by
    apply unit_of_small_K (d:=d) hn' (Eventually.of_forall fun i =>
      ⟨hdeg i,exp_pos _,(hv i).2⟩)
    filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with i hi
    exact ⟨hl i,he i,(hK i).trans hi⟩
  obtain ⟨c,hc,hu⟩ := high_compact hd hne hr hs hk hn hn' hreg hg hh hbad hv hunit hlow
  obtain ⟨i,hi,hi'⟩ := (hu.and (ht.eventually (gt_mem_nhds hc))).exists
  exact not_le.mpr hi' (hi.trans (hK i))

end
end Transition.Table
#print axioms Transition.Table.high_compact
#print axioms Transition.Table.high_no_failure
