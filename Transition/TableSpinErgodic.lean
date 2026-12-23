import Transition.TableSpinInvariant
import Transition.TableSpinLift
import Transition.SmallActivityBridgeCoefficients
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory Band
open scoped Topology ENNReal
set_option maxHeartbeats 750000

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {i : V} {T : SimpleGraph V}
   {σ : Measure (V → Bool)} {l : ℝ}


variable [Countable V] [IsProbabilityMeasure σ]

theorem spinErgodic (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hu : l ≤ 1.05)
    {ε : ℝ} (hc : Coefficients d ε) {f : (V → Bool) → ℝ} (hf : Measurable f)
    (hi : ∀ i, ∀ᵐ x ∂σ, f (spinToggle N i x) = f x) :
    ∀ᵐ x ∂σ, f x = ∫ y, f y ∂σ := by
  let ν := σ.map (spinRecord N)
  have hs := (spins_continuous (V:=V)).measurable
  have hr := spinRecord_measurable N
  letI : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_map hr.aemeasurable
  have he : ν.map spins = σ := by
    unfold ν
    rw [Measure.map_map hs hr]
    exact Measure.map_id
  have hh : TreeMarkovLaw T d (ν.map spins) l := he.symm ▸ hm
  obtain ⟨a⟩ := hN.forward
  obtain ⟨p,q,hpq,hM⟩ := markov_model (by have := hc.1;omega) hN hT hl hm a
  have hdec := (hc.2 l q hl hu hM.pos hM.lt hM.fix).1
  have hmix : Mixing T N a ν l p q :=
    ⟨spin_reversible hN hg hl,by rw [he];exact hM,hdec⟩
  have hfix (i : V) : ∀ᵐ t ∂ν, f (spins (shift i t)) = f (spins t) := by
    apply (ae_map_iff hr.aemeasurable
      (measurableSet_eq_fun ((hf.comp hs).comp (shift_continuous i).measurable) (hf.comp hs))).mpr
    exact hi i
  have hz (r : ℚ) : ∀ᵐ x ∂σ, f x < (r:ℝ) ↔ σ {y | f y < (r:ℝ)} ≠ 0 := by
    let D := {y | f y < (r:ℝ)}
    have hD : MeasurableSet D := hf measurableSet_Iio
    by_cases hd : σ D = 0
    · have h : ∀ᵐ x ∂σ, x ∉ D := by rw [ae_iff];simpa using hd
      exact h.mono fun _ hx => iff_of_false hx (not_not.mpr hd)
    have ha : Stable ν Set.univ (spins ⁻¹' D) :=
      ⟨hs hD,fun i _ => (hfix i).mono fun _ hi =>
        iff_of_eq (congrArg (· < (r:ℝ)) hi)⟩
    have ha' : ν (spins ⁻¹' D) ≠ 0 := by rw [← Measure.map_apply hs hD,he];exact hd
    have hcond := (hmix.invariant_law hpq hh ha ha').trans he
    have h : ∀ᵐ x ∂σ, x ∈ D := by
      rw [ae_iff]
      change σ Dᶜ = 0
      rw [← hcond,lawGiven,Measure.smul_apply,Measure.map_apply hs hD.compl,
        Measure.restrict_apply (hs hD.compl),Set.preimage_compl,Set.compl_inter_self,measure_empty,
        smul_zero]
    exact h.mono fun _ hx => iff_of_true hx hd
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr hz).exists
  have hconst : f =ᵐ[σ] (fun _ => f x) := by
    filter_upwards [ae_all_iff.mpr hz] with y hy
    rcases lt_trichotomy (f y) (f x) with h|h|h
    · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
      exact (not_le_of_gt ((hx r).mpr ((hy r).mp hr)) hr'.le).elim
    · exact h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact (not_le_of_gt ((hy r).mpr ((hx r).mp hr)) hr'.le).elim
  rw [integral_congr_ae hconst,integral_const,measureReal_univ_eq_one,one_smul]
  exact hconst

end
end Transition.Table


#print axioms Transition.Table.spinErgodic
