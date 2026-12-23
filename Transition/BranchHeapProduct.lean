import Transition.BranchHeapMarginal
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


variable {ρ : Measure Branch}

theorem bit_ext {ρ ν : Measure Branch} (h : ∀ c, bitPart ρ c = bitPart ν c) : ρ = ν := by
  have he (c : Bool) : ρ.restrict {x | x.1 = c} = ν.restrict {x | x.1 = c} := by
    have hg (μ : Measure Branch) :
        (bitPart μ c).map (fun z => (c,z)) = μ.restrict {x | x.1 = c} := by
      rw [bitPart,Measure.map_map (show Measurable (fun z : ℕ → Bool => (c,z)) from measurable_const.prodMk measurable_id) measurable_snd]
      refine Eq.trans (Measure.map_congr (g:=id) ?_) Measure.map_id
      have hs : MeasurableSet {x : Branch | x.1 = c} := measurable_fst (measurableSet_singleton _)
      filter_upwards [ae_restrict_mem hs] with x hx
      exact Prod.ext (show c = x.1 from Eq.symm hx) rfl
    rw [← hg ρ,← hg ν,h c]
  have hs : MeasurableSet {x : Branch | x.1 = true} := measurable_fst (measurableSet_singleton _)
  rw [← Measure.restrict_add_restrict_compl (μ:=ρ) hs,← Measure.restrict_add_restrict_compl (μ:=ν) hs,
    show {x : Branch | x.1 = true}ᶜ = {x | x.1 = false} by ext; simp,he,he]

theorem Layer.conditional [IsProbabilityMeasure ρ] (H : Layer b l q μ M spin T e)
    (p : Params b q l) (hρ : BranchLaw b l q ρ) (i : Fin b) (hS : StableFor μ T e i S) :
    (μ.restrict S).map (view spin e i) = μ S • ρ := by
  have hb : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<128*exp 32) p.big)
  have hc := H.parts_mass p i hS
  rw [measureReal_def (μ.restrict S),Measure.restrict_apply_univ,← hρ.vacantMass] at hc
  haveI : IsFiniteMeasure (part (μ.restrict S) spin e i false) := by unfold part; infer_instance
  haveI : IsFiniteMeasure (bitPart ρ false) := by unfold bitPart; infer_instance
  have hz := packet_map hb (H.parts_packet i hS) hρ.freeChildren measurable_id measurable_id
    (ENNReal.toReal_nonneg) hc
  rw [Measure.map_id,Measure.map_id,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hz
  apply bit_ext
  intro c
  rw [bit_view H.read]
  have hbit : bitPart (μ S • ρ) c = μ S • bitPart ρ c := by
    rw [bitPart,Measure.restrict_smul,Measure.map_smul]; rfl
  rw [hbit]
  cases c with
  | false => exact hz
  | true => rw [H.parts_db i hS,hz,hρ.occupied,Measure.restrict_smul,smul_comm]

theorem Layer.tensor [IsProbabilityMeasure ρ] (H : Layer b l q μ M spin T e)
    (p : Params b q l) (hρ : BranchLaw b l q ρ)
    (hS : MeasurableSet[M.sets] S) :
    (μ.restrict S).map (assemble e ∘ spin) =
      μ S • Measure.pi (fun _ : Fin b => ρ) := by
  have ht (A : Fin b → Set Branch) (hA : ∀ i, MeasurableSet (A i))
      (I : Finset (Fin b)) (U : Set Ω) (hU : ∀ i ∈ I, StableFor μ T e i U) :
      μ (U ∩ {x | ∀ i ∈ I, view spin e i x ∈ A i}) =
        μ U * ∏ i ∈ I, ρ (A i) := by
    induction I using Finset.induction_on generalizing U with
    | empty => simp
    | @insert i I hi ih =>
      have he : U ∩ {x | ∀ j ∈ insert i I, view spin e j x ∈ A j} =
          (U ∩ (view spin e i ⁻¹' A i)) ∩ {x | ∀ j ∈ I, view spin e j x ∈ A j} := by
        ext; simp [and_assoc]
      rw [he,ih _ (fun j hj => H.view_stable (i:=i) (j:=j) (fun hh => hi (hh.symm ▸ hj))
        (hA i) (hU j (mem_insert_of_mem hj))),prod_insert hi]
      have hv := congrArg (fun ξ : Measure Branch => ξ (A i)) (H.conditional p hρ i
        (hU i (mem_insert_self _ _)))
      dsimp only at hv
      rw [Measure.map_apply (view_meas H.read e i) (hA i),
        Measure.restrict_apply ((view_meas H.read e i) (hA i)),
        Set.inter_comm,Measure.smul_apply,smul_eq_mul] at hv
      rw [hv,mul_assoc]
  have hd (i : Fin b) : StableFor μ T e i S :=
    ⟨⟨H.sub S hS,fun v => H.inv S hS _⟩, H.inv S hS _⟩
  have hh := (assemble_meas e).comp H.read
  haveI : IsFiniteMeasure (μ S • Measure.pi (fun _ : Fin b => ρ)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have hspan (i : Fin b) := ρ.toFiniteSpanningSetsIn
  have hgen (i : Fin b) := (@MeasurableSpace.generateFrom_measurableSet Branch _)
  refine ext_of_generate_finite _
    (generateFrom_eq_pi hgen (fun i => (hspan i).isCountablySpanning)).symm
    (IsPiSystem.pi (fun i => MeasurableSpace.isPiSystem_measurableSet)) ?_ ?_
  rotate_left
  ·
    simp [Measure.map_apply hh MeasurableSet.univ]
  rintro _ ⟨A,hA,rfl⟩
  rw [Set.mem_univ_pi] at hA
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,Measure.map_apply hh
    (MeasurableSet.univ_pi hA),Measure.restrict_apply' (H.sub _ hS),Set.inter_comm]
  simpa only [view,Set.pi,Set.preimage,Function.comp_apply,Set.mem_setOf_eq,Finset.mem_univ,Set.mem_univ,true_implies] using ht A hA univ S (fun i _ => hd i)

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.tensor
