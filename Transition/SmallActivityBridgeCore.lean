import Transition.SmallActivityBridgeRound
import Transition.SmallActivityBridgeStudy
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν : Measure (Record V)} {C : ℝ} {y : ℕ → ℝ} {l : ℝ}

theorem realizes_sum {A : Type} (s : Finset A) {u : A → Vector ν}
    {f : A → Record V → ℝ} (h : ∀ a, (u a : Record V → ℝ) =ᵐ[ν] f a) :
    (⇑(∑ j ∈ s, u j)) =ᵐ[ν] (fun t => ∑ j ∈ s, f j t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), h i,ih] with t ht h₁ h₂
    rw [ht,Pi.add_apply,h₁,h₂]

def core (N : V → Fin d → V) (ν : Measure (Record V)) : Submodule ℝ (V → Vector ν) where
  carrier := {x | ∃ F, ScalarTest N F ∧ Realizes ν F x}
  add_mem' := by
    rintro x z ⟨F,hF,hx⟩ ⟨G,hG,hz⟩
    refine ⟨fun i t => F i t + G i t,⟨fun i => (hF.1 i).add (hG.1 i),?_⟩,?_⟩
    · intro m J g R W _ π hπ
      obtain ⟨Y,hY⟩ := hF.2 J g R π hπ
      obtain ⟨Z,hZ⟩ := hG.2 J g R π hπ
      exact ⟨fun X i => Y X i + Z X i,fun s i => congrArg₂ (· + ·) (hY s i) (hZ s i)⟩
    intro i
    exact (Lp.coeFn_add _ _).trans ((hx i).add (hz i))
  zero_mem' := by
    refine ⟨fun _ _ => 0,⟨fun _ => continuous_const,?_⟩,fun _ => Lp.coeFn_zero _ _ _⟩
    intro m J g R W _ π hπ
    exact ⟨fun _ _ => 0,fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨F,hF,hx⟩
    refine ⟨fun i t => c * F i t,⟨fun i => continuous_const.mul (hF.1 i),?_⟩,?_⟩
    · intro m J g R W _ π hπ
      obtain ⟨Y,hY⟩ := hF.2 J g R π hπ
      exact ⟨fun X i => c * Y X i,fun s i => congrArg (c * ·) (hY s i)⟩
    intro i
    exact (Lp.coeFn_smul c (x i)).trans ((hx i).const_smul c)

namespace Reversible
variable [Countable V] (h : Reversible N ν l)

theorem operator_realizes {x : Vector ν} {f : Record V → ℝ}
    (hf : (x : Record V → ℝ) =ᵐ[ν] f) (i : V) :
    (h.operator i x : Record V → ℝ) =ᵐ[ν] site N i l f := by
  filter_upwards [h.operator_spec i x,hf,(h.db i).toggles h.positive h.consistent hf]
    with t ht h₁ h₂
  rw [ht,site,site,h₁,h₂]

theorem round_realizes {x : Vector ν} {f : Record V → ℝ}
    (hf : (x : Record V → ℝ) =ᵐ[ν] f) (k : ℕ) (i : V) :
    (h.round k i x : Record V → ℝ) =ᵐ[ν] study N l f k i := by
  induction k generalizing i with
  | zero => exact h.operator_realizes hf i
  | succ k ih =>
    let s := ∑ j, h.round k (N i j) x
    have hs : (s : Record V → ℝ) =ᵐ[ν] (fun t => ∑ j, study N l f k (N i j) t) :=
      realizes_sum univ (u:=fun j => h.round k (N i j) x)
        (f:=fun j => study N l f k (N i j)) (fun j => ih (N i j))
    rw [h.round_succ,blend]
    filter_upwards [Lp.coeFn_smul ((d:ℝ)+1)⁻¹ (h.operator i x + s),
      Lp.coeFn_add (h.operator i x) s,h.operator_realizes hf i,hs] with t ht ht' h₁ h₂
    exact ht.trans (by rw [Pi.smul_apply,ht',Pi.add_apply,h₁,h₂,study];rfl)

theorem round_core (k : ℕ) {x : V → Vector ν} (hx : x ∈ core N ν) :
    (fun i => h.round k i (x i)) ∈ core N ν := by
  obtain ⟨F,hF,hx⟩ := hx
  exact ⟨_,hF.study l k,fun i => h.round_realizes (hx i) _ _⟩

end Reversible
end
end Transition.Table
#print axioms Transition.Table.Reversible.round_core