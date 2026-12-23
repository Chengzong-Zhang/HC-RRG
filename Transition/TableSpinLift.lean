import Transition.TableSpinDB
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Transition.SmallActivityBridgeDensity
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory Band
open scoped Topology ENNReal
set_option maxHeartbeats 750000

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {i : V} {T : SimpleGraph V}
   {σ : Measure (V → Bool)} {l : ℝ}


def Supported (N : V → Fin d → V) (s : V → Bool) :=
  ∀ v, s v = true → ∀ i, s (N v i) = false

variable {s : V → Bool}

theorem spin_fixed (N : V → Fin d → V) (i : V) (s : V → Bool) {v : V} (h : v ≠ i) :
    spinToggle N i s v = s v := Function.update_of_ne h _ _

theorem spin_flip (N : V → Fin d → V) (i : V) (s : V → Bool) :
    spinToggle N i s i = true ↔ s ∈ spinFree N i := by
  simp [spinToggle,spinFree]

theorem Supported.step (h : Supported N s) (hN : TreePorts T N) (u : V) :
    Supported N (spinToggle N u s) := by
  intro v hv i
  by_cases hv' : v = u
  · subst v
    rw [spin_fixed _ _ _ (hN.adj u i).ne.symm]
    exact ((spin_flip _ _ _).mp hv).2 i
  rw [spin_fixed _ _ _ hv'] at hv
  by_cases hi : N v i = u
  · subst u
    obtain ⟨j,hj⟩ := hN.complete _ _ (hN.adj v i).symm
    apply Bool.eq_false_iff.mpr
    intro hh
    exact Bool.false_ne_true ((((spin_flip _ _ _).mp hh).2 j).symm.trans (hj.symm ▸ hv))
  rw [spin_fixed _ _ _ hi]
  exact h v hv i

theorem Supported.twice (h : Supported N s) (hN : TreePorts T N) (u : V) :
    spinToggle N u (spinToggle N u s) = s := by
  funext v
  by_cases he : v = u
  · subst v
    rw [Bool.eq_iff_iff,spin_flip]
    constructor
    · intro h₁
      by_contra h₂
      have hv : s ∈ spinFree N u := ⟨Bool.eq_false_iff.mpr h₂,fun i =>
        (spin_fixed _ _ _ (hN.adj u i).ne.symm).symm.trans (h₁.2 i)⟩
      exact Bool.false_ne_true (h₁.1.symm.trans ((spin_flip _ _ _).mpr hv))
    intro h₁
    refine ⟨Bool.eq_false_iff.mpr fun h₂ => ?_,fun j => ?_⟩
    · exact Bool.false_ne_true (((spin_flip _ _ _).mp h₂).1.symm.trans h₁)
    rw [spin_fixed _ _ _ (hN.adj u j).ne.symm]
    exact h u h₁ j
  rw [spin_fixed _ _ _ he,spin_fixed _ _ _ he]

def spun (N : V → Fin d → V) (s : V → Bool) (L : List V) :=
  L.foldl (fun t i => spinToggle N i t) s

def spinRecord (N : V → Fin d → V) (s : V → Bool) : Record V :=
  (fun v L => spun N s L v,fun _ _ => 0)

theorem spinRecord_measurable (N : V → Fin d → V) : Measurable (spinRecord N) := by
  have h (L : List V) : Measurable (fun s => spun N s L) := by
    induction L with
    | nil => exact measurable_id
    | cons v L ih => exact ih.comp (spinToggle_measurable N v)
  exact Measurable.prodMk (measurable_pi_lambda _ fun v =>
    measurable_pi_lambda _ fun L => (measurable_pi_apply v).comp (h L)) measurable_const

theorem spin_after (N : V → Fin d → V) (s : V → Bool) (L : List V) :
    after L (spinRecord N s) = spinRecord N (spun N s L) := by
  simp only [after,spinRecord,spun,List.foldl_append]

theorem spin_shift (N : V → Fin d → V) (s : V → Bool) (i : V) :
    shift i (spinRecord N s) = spinRecord N (spinToggle N i s) := rfl

theorem Supported.consistent (h : Supported N s) (hN : TreePorts T N) :
    Consistent N (spinRecord N s) := by
  have hp (L : List V) : Supported N (spun N s L) := by
    induction L generalizing s with
    | nil => exact h
    | cons i _ ih => exact ih (h.step hN i)
  have hout (L : List V) (i : V) (hi : i ∉ L) : spun N s L i = s i := by
    clear hp h
    induction L generalizing s with
    | nil => rfl
    | cons v L ih =>
      exact (ih (s:=spinToggle N v s) fun he => hi (List.mem_cons_of_mem _ he)).trans
        (spin_fixed _ _ _ (fun he => hi (List.mem_cons.mpr (Or.inl he))))
  constructor
  · intro L M he
    rw [spin_after,spin_after]
    apply congrArg (spinRecord N)
    funext i
    by_cases hi : i ∈ L++M
    · exact he i hi
    rw [List.mem_append,not_or] at hi
    exact (hout L i hi.1).trans (hout M i hi.2).symm
  · intro L u
    rw [spin_after,spin_shift,spin_shift,(hp L).twice hN u]
  · intro L u
    rw [spin_after,spin_shift]
    change (if spinToggle N u (spun N s L) u then (1:ℝ) else 0) =
      if Table.legal N u (spinRecord N (spun N s L)) then 1 else 0
    by_cases h₁ : (spun N s L) ∈ spinFree N u
    · rw [if_pos ((spin_flip _ _ _).mpr h₁),if_pos (show Table.legal N u (spinRecord N (spun N s L)) from h₁)]
    rw [if_neg (mt (spin_flip _ _ _).mp h₁),if_neg (show ¬ Table.legal N u (spinRecord N (spun N s L)) from h₁)]
  · intro L u i he
    rw [spin_after,spin_shift]
    exact spin_fixed _ _ _ he.symm
  intro L u
  exact mul_zero _

variable [Countable V] [IsProbabilityMeasure σ]

theorem spin_reversible (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l) :
    Reversible N (σ.map (spinRecord N)) l := by
  have hm := spinRecord_measurable N
  have hr : Set.range (spinRecord N) = {t | spinRecord N (spins t) = t} := by
    ext t
    constructor
    · rintro ⟨s,rfl⟩
      rfl
    exact fun h => ⟨spins t,h⟩
  have hem : MeasurableEmbedding (spinRecord N) := by
    apply MeasurableEmbedding.of_measurable_inverse hm _ spins_continuous.measurable (fun _ => rfl)
    rw [hr]
    have he : {t | spinRecord N (spins t) = t} =
        {t | ∀ v L, ((spinRecord N (spins t)).1 v L = t.1 v L) ∧
           ((spinRecord N (spins t)).2 v L = t.2 v L)} := by
      ext t
      exact ⟨fun ht v L => by rw [show spinRecord N (spins t) = t from ht]; simp,
        fun ht => Prod.ext (funext fun v => funext fun L => (ht v L).1)
          (funext fun v => funext fun L => (ht v L).2)⟩
    rw [he]
    simp only [Set.setOf_forall,Set.setOf_and]
    refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun L =>
      MeasurableSet.inter ?_ ?_
    · let pr : Record V → Bool := fun t => t.1 v L
      have hp : Measurable pr := by unfold pr; fun_prop
      exact ((hp.comp (hm.comp spins_continuous.measurable)).prodMk hp)
        (show MeasurableSet {p : Bool × Bool | p.1 = p.2} from (Set.toFinite _).measurableSet)
    let pr : Record V → ℝ := fun t => t.2 v L
    have hp : Measurable pr := by unfold pr; fun_prop
    exact measurableSet_eq_fun (hp.comp (hm.comp spins_continuous.measurable)) hp
  refine ⟨hl,hem.ae_map_iff.mpr ?_,fun i => ?_⟩
  · exact (spinSupport hN hg hl).mono fun _ hx => Supported.consistent hx hN
  unfold MeasureDB
  rw [Measure.restrict_map hm (occupied_measurable i),Measure.restrict_map hm (free_measurable N i)]
  change (σ.restrict {x | x i = true}).map (spinRecord N) =
    ENNReal.ofReal l • ((σ.restrict (spinFree N i)).map (spinRecord N)).map (shift i)
  rw [spinDB hN hg hl,Measure.map_smul,Measure.map_map hm (spinToggle_measurable N i),
    Measure.map_map (shift_continuous _).measurable hm]
  rfl

end
end Transition.Table


#print axioms Transition.Table.spin_reversible
