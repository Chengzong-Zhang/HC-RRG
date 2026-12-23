import Transition.SmallActivityBridgeDensity
import Transition.SmallActivityBridgeUnique
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory Band
open scoped Topology ENNReal
set_option maxHeartbeats 750000

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {i : V} {T : SimpleGraph V}
   {σ : Measure (V → Bool)} {l : ℝ}

open SimpleGraph
variable {ν : Measure (Record V)} {p q : ℝ} {a : Forward N}
  {A : Set (Record V)} [Countable V] [IsProbabilityMeasure ν]

def lawGiven (ν : Measure (Record V)) (A : Set (Record V)) :=
  (ν A)⁻¹ • (ν.restrict A).map spins

omit [Countable V] [IsProbabilityMeasure ν] in
theorem lawGiven_real (h : Measurable (spins (V:=V))) {D : Set (V → Bool)}
    (hD : MeasurableSet D) :
    (lawGiven ν A).real D = (ν.real A)⁻¹ * ν.real (A ∩ spins ⁻¹' D) := by
  rw [lawGiven,measureReal_def,Measure.smul_apply,Measure.map_apply h hD,
    Measure.restrict_apply (h hD),smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    measureReal_def,measureReal_def,Set.inter_comm]

theorem lawGiven_prob (hp : ν A ≠ 0) : IsProbabilityMeasure (lawGiven ν A) := by
  constructor
  rw [lawGiven,Measure.smul_apply,Measure.map_apply spins_continuous.measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

theorem Mixing.invariant_law (h : Mixing T N a ν l p q) (hpq : p = q/(1+q))
    (hm : TreeMarkovLaw T d (ν.map spins) l)
    (ha : Stable ν Set.univ A) (ha' : ν A ≠ 0) :
    lawGiven ν A = ν.map spins := by
  letI := lawGiven_prob ha'
  letI := h.markov.prob
  apply TreeLaw.unique h.markov.tree h.rev.positive.le _ hm
  have hs := (spins_continuous (V:=V)).measurable
  have hmass : (ν.real A)⁻¹ * ν.real A = 1 :=
    inv_mul_cancel₀ (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ha')
  have hmain (v : V) : (lawGiven ν A).real {s | s v = true} = p := by
    have hv : MeasurableSet {s : V → Bool | s v = true} :=
      (show Measurable (fun s : V → Bool => s v) from measurable_pi_apply v) (measurableSet_singleton true)
    have hp := h.markov.marginal v
    rw [measureReal_def,Measure.map_apply hs hv] at hp
    change ν.real (bit v true) = p at hp
    have hu : Stable ν Set.univ Set.univ :=
      ⟨MeasurableSet.univ,fun _ _ => Eventually.of_forall fun _ => Iff.rfl⟩
    have he : ν.real (bit v true) = l * density d l q := by
      simpa only [Set.univ_inter,h.free_mass] using stable_db h.rev hu (Set.mem_univ v)
    rw [lawGiven_real hs hv]
    change (ν.real A)⁻¹ * ν.real (A ∩ bit v true) = p
    rw [stable_db h.rev ha (Set.mem_univ v),h.invariant_free ha,← hp,he]
    rw [mul_left_comm l,← mul_assoc,hmass,one_mul]
  obtain ⟨p',hp',hp'',he,hh⟩ := hm
  obtain ⟨v₀⟩ := h.markov.tree.1.nonempty
  have hpp : p = p' := (h.markov.marginal v₀).symm.trans (hh v₀).1
  subst p'
  have hq : p/(1-p) = q := by
    have hh : 0 < 1-p := by linarith only [hp'']
    rw [eq_div_iff (by have := h.markov.pos; positivity : 1+q ≠ 0)] at hpq
    rw [div_eq_iff hh.ne']
    linarith only [hpq]
  refine ⟨p,hp',hp'',he,fun v => ⟨hmain v,?_⟩⟩
  intro u hu S hv hh y b
  obtain ⟨j,rfl⟩ := h.markov.ports.complete _ _ hu
  let D := {s : V → Bool | ∀ k : ↑S, s k.val = y k}
  have hD : MeasurableSet D := by
    simpa only [D,funext_iff,readSpin] using read_measurable S y
  have hv' : MeasurableSet {s : V → Bool | s (N v j) = b} :=
    (show Measurable (fun s : V → Bool => s (N v j)) from measurable_pi_apply _) (measurableSet_singleton b)
  have ht : Stable ν (Side a v j) (spins ⁻¹' D) := by
    refine ⟨hs hD,fun i hi => ?_⟩
    obtain ⟨m,hm⟩ := hi
    obtain ⟨r,hr,_⟩ := (sites_path h.markov.ports a h.markov.tree.2 m v j i).mp hm
    have hi' : i ∉ S := fun hS => hh i hS r hr
    filter_upwards [h.rev.consistent] with t hx
    exact forall_congr' fun k => iff_of_eq (congrArg (· = y k)
      (hx.fixed [] i k.val (fun e => hi' (e.symm ▸ k.property))))
  have hchild := h.child v j ((ha.mono (Set.subset_univ _)).inter ht)
    (c:=y ⟨v,hv⟩) (fun _ ht => ht.2 ⟨v,hv⟩) b
  dsimp only
  change (lawGiven ν A).real (D ∩ {s | s (N v j) = b}) = (lawGiven ν A).real D * _
  rw [lawGiven_real hs (hD.inter hv'),lawGiven_real hs hD,Set.preimage_inter,← Set.inter_assoc,hq]
  exact (congrArg ((ν.real A)⁻¹ * ·) hchild).trans (mul_assoc _ _ _).symm

end
end Transition.Table


#print axioms Transition.Table.Mixing.invariant_law
