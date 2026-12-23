import Transition.BranchHeapParts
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


def bitPart (ρ : Measure Branch) (c : Bool) :=
  (ρ.restrict {x | x.1 = c}).map Prod.snd

/-- The branch law has Bernoulli q root, the independent child
broadcast when vacant, and the child-vacancy restriction when occupied. -/
structure BranchLaw (b : ℕ) (l q : ℝ) (ρ : Measure Branch) : Prop where
  vacantMass : (bitPart ρ false).real Set.univ = 1-q
  freeChildren : PacketLaw b q (bitPart ρ false) id
  occupied : bitPart ρ true = ENNReal.ofReal l • (bitPart ρ false).restrict (vacant b id)

theorem bit_view (hs : Measurable spin) (e : Fin b → ℕ → ℕ) (i : Fin b) (c : Bool) :
    bitPart (μ.map (view spin e i)) c = part μ spin e i c := by
  rw [bitPart,Measure.restrict_map (view_meas hs e i) (show MeasurableSet {x : Branch | x.1 = c} from measurable_fst (measurableSet_singleton _)),
    Measure.map_map measurable_snd (view_meas hs e i)]
  rfl

theorem PacketLaw.map_id (h : PacketLaw b q μ spin) (hs : Measurable spin) :
    PacketLaw b q (μ.map spin) id := by
  intro k w y
  have hh := past_meas (measurable_id (α:=ℕ → Bool)) b k
  have hp := packet_meas (measurable_id (α:=ℕ → Bool)) b k
  rw [weight,measureReal_def,measureReal_def,historyAtom,historyAtom,
    Measure.map_apply hs ((hh.prodMk hp) (measurableSet_singleton _)),
    Measure.map_apply hs (hh (measurableSet_singleton _))]
  exact h k w y

theorem Layer.parts_packet (H : Layer b l q μ M spin T e) (i : Fin b)
    (hS : StableFor μ T e i S) :
    PacketLaw b q (part (μ.restrict S) spin e i false) id := by
  have h := (H.below i).on_label hS.1
  rw [Measure.restrict_comm hS.1.1] at h
  exact h.map_id (H.below i).read

theorem part_mass (hs : Measurable spin) (e : Fin b → ℕ → ℕ) (i : Fin b) (c : Bool) :
    (part μ spin e i c).real Set.univ = μ.real (slice spin i.val c) := by
  have hr : Measurable (subspin spin (e i)) :=
    measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp hs
  rw [part,measureReal_def,Measure.map_apply hr MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ]
  rfl

theorem Layer.parts_mass (H : Layer b l q μ M spin T e) (p : Params b q l)
    (i : Fin b) (hS : StableFor μ T e i S) :
    (part (μ.restrict S) spin e i false).real Set.univ =
      (μ.restrict S).real Set.univ * (1-q) := by
  let ν := μ.restrict S
  let z := part ν spin e i false
  have h₁ : (part ν spin e i true).real Set.univ = l * z.real (vacant b id) := by
    unfold ν
    rw [H.parts_db i hS,measureReal_def,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,ENNReal.toReal_mul,ENNReal.toReal_ofReal p.pos.le]
    rfl
  have h₂ : z.real (vacant b id) = z.real Set.univ * (1-q)^b := by
    let w : History b 0 := fun i => Fin.elim0 i
    have he : historyAtom (past b (id : (ℕ → Bool) → ℕ → Bool) 0) w = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ => Subsingleton.elim _ _
    have h := H.parts_packet i hS 0 w (fun _ => false)
    rw [history_pair_atom,weight,he,Set.univ_inter,rate,
      if_pos (show free w from fun i => Fin.elim0 i)] at h
    simpa only [mass,Bool.false_eq_true,if_false,prod_const,card_univ,Fintype.card_fin] using h
  have h₃ : (part ν spin e i true).real Set.univ + z.real Set.univ = ν.real Set.univ := by
    rw [part_mass H.read,show z = part ν spin e i false from rfl,part_mass H.read]
    rw [show slice spin i.val false = (slice spin i.val true)ᶜ by ext; simp [slice],
      measureReal_compl (slice_meas H.read _ _)]
    ring
  have he := p.fixed
  rw [pow_succ] at he
  rw [h₁,h₂] at h₃
  change z.real Set.univ = ν.real Set.univ * (1-q)
  rw [← h₃]
  linarith only [congrArg (fun a => a*z.real Set.univ) he]

theorem Layer.branch_law [IsProbabilityMeasure μ] (H : Layer b l q μ M spin T e)
    (p : Params b q l) (i : Fin b) :
    BranchLaw b l q (μ.map (view spin e i)) := by
  have h := stable_all μ T e i
  constructor
  · rw [bit_view H.read]
    simpa using H.parts_mass p i h
  · rw [bit_view H.read]
    simpa only [Measure.restrict_univ] using H.parts_packet i h
  rw [bit_view H.read,bit_view H.read]
  simpa only [Measure.restrict_univ] using H.parts_db i h

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.branch_law
