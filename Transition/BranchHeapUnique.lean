import Transition.BranchHeapLemma
import Mathlib.MeasureTheory.Constructions.Pi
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


theorem packet_eq {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsFiniteMeasure ν] {read : Ω' → ℕ → Bool}
    (h : PacketLaw b q μ spin) (g : PacketLaw b q ν read)
    {c : ℝ} (hc : μ.real Set.univ = c*ν.real Set.univ) (k : ℕ) (w : History b k) :
    weight b μ spin k w = c * weight b ν read k w := by
  induction k with
  | zero =>
    have hx {X : Type} (s : X → ℕ → Bool) : historyAtom (past b s 0) w = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ => Subsingleton.elim _ _
    rw [weight,weight,hx,hx,hc]
  | succ k ih =>
    let a : History b k := fun j => w j.castSucc
    let y := w (Fin.last k)
    have hx {X : Type} (s : X → ℕ → Bool) : historyAtom (past b s (k+1)) w =
        historyAtom (fun x => (past b s k x,packet b s k x)) (a,y) := by
      ext x
      simp only [historyAtom,Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,
        funext_iff,past]
      exact ⟨fun h => ⟨fun j => h j.castSucc,h (Fin.last k)⟩,
        fun h j => Fin.lastCases h.2 h.1 j⟩
    rw [weight,weight,hx,hx,h k a y,g k a y,ih,mul_assoc]

theorem packet_map {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsFiniteMeasure ν] {read : Ω' → ℕ → Bool}
    (hb : 0 < b) (h : PacketLaw b q μ spin) (g : PacketLaw b q ν read)
    (hs : Measurable spin) (ht : Measurable read) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : μ.real Set.univ = c*ν.real Set.univ) :
    μ.map spin = ENNReal.ofReal c • ν.map read := by
  have hm (k : ℕ) : μ.map (past b spin k) = ENNReal.ofReal c • ν.map (past b read k) := by
    apply Measure.ext_of_singleton
    intro w
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (past_meas hs b k) (measurableSet_singleton _),
      Measure.map_apply (past_meas ht b k) (measurableSet_singleton _)]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc₀]
    exact packet_eq h g hc k w
  have hg (A : Set (ℕ → Bool)) (hA : A ∈ measurableCylinders (fun _ : ℕ => Bool)) :
      μ.map spin A = (ENNReal.ofReal c • ν.map read) A := by
    obtain ⟨S,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hA
    let k := S.sup id+1
    let r (w : History b k) (j : ↑S) :=
      w ⟨j.val/b,Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
        (show j.val ≤ S.sup id from le_sup (f:=id) j.property))⟩ ⟨j.val%b,Nat.mod_lt _ hb⟩
    have he {X : Type} (s : X → ℕ → Bool) : (fun x => S.restrict (s x)) =
        r ∘ past b s k := by
      funext x j
      simp only [r,Function.comp_apply,past,packet,Nat.div_add_mod]
      rfl
    have h₂ := congrArg (Measure.map r) (hm k)
    rw [Measure.map_smul,Measure.map_map (measurable_of_finite r) (past_meas hs b k),
      Measure.map_map (measurable_of_finite r) (past_meas ht b k),← he,← he] at h₂
    have hr : Measurable (fun x : ℕ → Bool => S.restrict x) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply j.val
    have h₃ : (μ.map spin).map (fun x => S.restrict x) =
        (ENNReal.ofReal c • ν.map read).map (fun x => S.restrict x) := by
      rw [Measure.map_smul,Measure.map_map hr hs,Measure.map_map hr ht]
      exact h₂
    exact (Measure.map_apply hr hB).symm.trans
      ((congrArg (fun η => η B) h₃).trans (Measure.map_apply hr hB))
  haveI : IsFiniteMeasure (ENNReal.ofReal c • ν.map read) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders hg (hg _ (univ_mem_measurableCylinders _))

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.packet_map
