import Transition.SmallActivityBridgeData
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}
variable {T : SimpleGraph V} {C M a : ℝ} {k : ℕ → Option ℕ} {y : ℕ → ℝ}
open Bridge

def tableEnergy (ν : Measure (Record V)) (o : V) (l : ℝ) :=
  l * ∫ x, square o x ∂ν

def tableK (ν : Measure (Record V)) (T : SimpleGraph V) (N : V → Fin d → V)
    (o : V) (l : ℝ) :=
  (1+l)*tableEnergy ν o l + l^2 * (∫ x, adjacent N o x ∂ν) +
    (∫ x, ∑' j, remoteCost T N o l j x ∂ν)

structure Counterexample (T : SimpleGraph V) (N : V → Fin d → V) (o : V)
    (ν : Measure (Record V)) (C B : ℝ) (y : ℕ → ℝ) : Prop
    extends LimitData T N o ν C B y where
  positive : 0 < tableEnergy ν o (y 0)
  unit : tableEnergy ν o (y 0) ≤ 1
  violation : tableK ν T N o (y 0) < tableEnergy ν o (y 0)/4

theorem obstruction_limit [Countable V] (hn : ∀ i, 0 < n i) (ha : 0 < a)
    (hv : ∀ i, a ≤ v i ∧ v i ≤ 1.05)
    (hd : ∀ i, DegreeLE (G i) d) (hG : ∀ᶠ i in atTop, Lower (G i) C)
    (ht : T.Connected) (hN : TreePorts T N) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hu : ∀ i, Uniform (p i) (π i) o) (hp : ∀ i, IsProbability (p i))
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hr : Envelope n G v R)
    (ho : Obstruction n G v R k g M φ y) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν, DrawLimit G v g R p π ψ ν ∧
      (∀ i, normSq (hardCore (G (ψ i)) (fun _ => v (ψ i))) (R (ψ i)) = 1) ∧
      Tendsto (v ∘ ψ) atTop (𝓝 (y 0)) ∧
      Counterexample T N o ν C (Real.sqrt (M/a)) y := by
  obtain ⟨i₀,h₀⟩ := eventually_atTop.1 (ho.mono.tendsto_atTop.eventually (hr.1.and ho.normal))
  let τ := fun i => i₀+i
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_left h _
  let ρ := φ ∘ τ
  have hρ : StrictMono ρ := ho.mono.comp hτ
  have hρ' := hρ.tendsto_atTop
  have h₁ (i) := h₀ (τ i) (Nat.le_add_right i₀ i)
  have hR (i) : normSq (hardCore (G (ρ i)) (fun _ => v (ρ i))) (R (ρ i)) = 1 := (h₁ i).1.2
  have hconv : Convergent (n ∘ ρ) (fun i => G (ρ i)) (v ∘ ρ) (fun i => R (ρ i))
      (fun i => g (ρ i)) (k ∘ ρ) id y := fun j => (ho.convergent j).comp hτ.tendsto_atTop
  obtain ⟨χ,hχ,μ,hμ,hs⟩ := limit_data (n:=n ∘ ρ) (G:=fun i => G (ρ i)) (v:=v ∘ ρ)
    (W:=fun i => W (ρ i)) (p:=fun i => p (ρ i)) (π:=fun i => π (ρ i))
    (R:=fun i => R (ρ i)) (g:=fun i => g (ρ i)) (fun i => hn _) ha (fun i => hv _)
    (fun i => hd _) (hρ'.eventually hG) ht hN (fun i => hπ _) (fun i => hu _)
    (fun i => hp _) hR (hr.2.comp hρ') (fun r => (hbad r).comp hρ') ho.positive
    (fun i => (h₁ i).2.1) (fun i => (h₁ i).2.2.2) hconv (fun j => (ho.partial_le j).2)
  refine ⟨ρ ∘ χ,hρ.comp hχ,μ,hμ,fun i => hR _,(hconv 0).comp hχ.tendsto_atTop,hs,?_,?_,?_⟩
  · unfold tableEnergy;rw [hs.root];exact ho.energy.1
  · unfold tableEnergy;rw [hs.root];exact ho.energy.2
  unfold tableK tableEnergy
  rw [hs.root,hs.edge]
  exact lt_of_le_of_lt (add_le_add le_rfl hs.energy) ho.violation
end
end Transition.Table
#print axioms Transition.Table.obstruction_limit