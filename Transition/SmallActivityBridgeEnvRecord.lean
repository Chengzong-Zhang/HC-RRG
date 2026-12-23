import Transition.SmallActivityBridgeAction
import Transition.TableSpinDB
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}
variable {e : T ≃g T} {w z : V}

namespace Env
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {σ : Measure (V → Bool)}
abbrev World (Ω V : Type) := Ω × (V → Bool)
variable {F : V → World Ω V → ℝ} {x : World Ω V} {s : V → Bool}


def tick (N : V → Fin d → V) (i : V) : World Ω V → World Ω V :=
  Prod.map id (spinToggle N i)

theorem tick_measurable (N : V → Fin d → V) (i : V) : Measurable (tick (Ω:=Ω) N i) :=
  measurable_id.prodMap (spinToggle_measurable _ _)

def play (N : V → Fin d → V) : List V → World Ω V → World Ω V
  | [], x => x
  | i::L, x => play N L (tick N i x)

theorem play_measurable (N : V → Fin d → V) (L : List V) : Measurable (play (Ω:=Ω) N L) := by
  induction L with
  | nil => exact measurable_id
  | cons i L ih => exact ih.comp (tick_measurable N i)

theorem play_append (N : V → Fin d → V) (L M : List V) (x : World Ω V) :
    play N (L++M) x = play N M (play N L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih => rw [List.cons_append,play,ih,play]

theorem play_fst (N : V → Fin d → V) (L : List V) (x : World Ω V) : (play N L x).1 = x.1 := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih => rw [play,ih];rfl

theorem play_fixed (N : V → Fin d → V) (L : List V) (x : World Ω V)
    (hz : z ∉ L) : (play N L x).2 z = x.2 z := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [List.mem_cons,not_or] at hz
    rw [play,ih _ hz.2]
    exact Function.update_of_ne hz.1 _ _

def observe (N : V → Fin d → V) (F : V → World Ω V → ℝ) (x : World Ω V) : Record V :=
  (fun i L => (play N L x).2 i,fun i L => F i (play N L x))

theorem observe_measurable (N : V → Fin d → V) (hf : ∀ v, Measurable (F v)) :
    Measurable (observe N F) :=
  (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun L =>
    (measurable_pi_apply i).comp (measurable_snd.comp (play_measurable N L))).prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun L =>
      (hf i).comp (play_measurable N L))

theorem observe_after (L : List V) (x : World Ω V) :
    after L (observe N F x) = observe N F (play N L x) := by
  apply Prod.ext <;> funext i M <;> simp only [after,observe,play_append]

def Valid (N : V → Fin d → V) (s : V → Bool) :=
  ∀ v, s v = true → ∀ i, s (N v i) = false

theorem Valid.next (hN : TreePorts T N) (hs : Valid N s) (v : V) : Valid N (spinToggle N v s) := by
  intro w hw i
  by_cases h : w = v
  · subst w
    rw [spinToggle,Function.update_self,decide_eq_true_eq] at hw
    rw [spinToggle,Function.update_of_ne (hN.adj v i).ne.symm]
    exact hw.2 _
  rw [spinToggle,Function.update_of_ne h] at hw
  by_cases he : N w i = v
  · subst v
    obtain ⟨j,hj⟩ := hN.complete (N w i) _ (hN.adj w i).symm
    rw [spinToggle,Function.update_self,decide_eq_false_iff_not]
    exact fun he => (Ne.symm Bool.false_ne_true) (hw.symm.trans (by simpa only [hj] using he.2 j))
  rw [spinToggle,Function.update_of_ne he]
  exact hs w hw i

theorem Valid.play (hN : TreePorts T N) (hs : Valid N x.2) (L : List V) :
    Valid N (Env.play N L x).2 := by
  induction L generalizing x with
  | nil => exact hs
  | cons v L ih => exact ih (x:=tick N v x) (hs.next hN v)

theorem Valid.twice (hN : TreePorts T N) (hs : Valid N x.2) (v : V) :
    tick N v (tick N v x) = x := by
  refine Prod.ext rfl (funext fun w => ?_)
  by_cases h : w = v
  · subst w
    change spinToggle N v (spinToggle N v x.2) v = _
    have he (j) : spinToggle N v x.2 (N v j) = x.2 (N v j) :=
      Function.update_of_ne (hN.adj v j).ne.symm _ _
    rw [spinToggle,Function.update_self]
    simp_rw [he]
    rw [spinToggle,Function.update_self]
    cases hx : x.2 v
    · by_cases h : ∀ j, x.2 (N v j) = false <;> simp [h]
    simp [hs v hx]
  simp [tick,spinToggle,h]

def Supported (N : V → Fin d → V) (F : V → World Ω V → ℝ) :=
  ∀ v x, x.2 ∉ spinFree N v → F v x = 0

theorem observe_consistent (hN : TreePorts T N) (hs : Valid N x.2) (hf : Supported N F) :
    Consistent N (observe N F x) := by
  constructor
  · intro L M he
    rw [observe_after,observe_after]
    apply congrArg (observe N F)
    refine Prod.ext ((play_fst _ _ _).trans (play_fst _ _ _).symm) (funext fun i => ?_)
    by_cases hi : i ∈ L ++ M
    · exact he i hi
    rw [List.mem_append,not_or] at hi
    rw [play_fixed _ _ _ hi.1,play_fixed _ _ _ hi.2]
  · intro L v
    rw [observe_after]
    exact congrArg (observe N F) ((hs.play hN L).twice hN v)
  · intro L v
    rw [observe_after]
    change (if spinToggle N v (play N L x).2 v then (1:ℝ) else 0) = _
    simp [spinToggle,freeIndicator,legal,observe,play]
  · intro L v w he
    rw [observe_after]
    exact Function.update_of_ne he.symm _ _
  intro L v
  rw [observe_after]
  by_cases h : (play N L x).2 ∈ spinFree N v
  · rw [(free_eq N v (observe N F (play N L x))).mpr h,one_mul]
  change _ * F v (play N L x) = F v (play N L x)
  rw [hf _ _ h,mul_zero]
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.observe_consistent
