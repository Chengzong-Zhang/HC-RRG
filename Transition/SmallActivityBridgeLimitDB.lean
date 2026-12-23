import Transition.SmallActivityBridgeDrawLimit
import Transition.SmallActivityBridgeDrawDB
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

def freeIndicator (N : V → Fin d → V) (o : V) (x : Record V) : ℝ := if legal N o x then 1 else 0

theorem free_continuous (N : V → Fin d → V) (o : V) : Continuous (freeIndicator N o) := by
  let f (x : Bool × (Fin d → Bool)) : ℝ :=
    if x.1 = false ∧ ∀ i, x.2 i = false then 1 else 0
  let a (x : Record V) := (x.1 o [],fun i => x.1 (N o i) [])
  have ha : Continuous a := by unfold a;fun_prop
  convert (continuous_of_discreteTopology (f:=f)).comp ha using 1
  funext x
  unfold freeIndicator legal
  simp [Function.comp_def,f,a]

theorem continuous_occupied (o : V) {f : Record V → ℝ} (hf : Continuous f) :
    Continuous (occupied o f) := by
  let a (x : Record V) := x.1 o []
  let b (c : Bool) : ℝ := if c then 1 else 0
  have ha : Continuous a := by unfold a;fun_prop
  have h := ((continuous_of_discreteTopology (f:=b)).comp ha).mul hf
  simpa only [Function.comp_def,b,a,ite_mul,one_mul,zero_mul,occupied] using h

theorem continuous_birthTest (N : V → Fin d → V) (o : V) {f : Record V → ℝ} (hf : Continuous f) :
    Continuous (birthTest N o f) := by
  have h := (free_continuous N o).mul (hf.comp (shift_continuous o))
  simpa only [Function.comp_def,freeIndicator,ite_mul,one_mul,zero_mul,birthTest] using h

def ContinuousDB (N : V → Fin d → V) (o : V) (ν : Measure (Record V)) (l : ℝ) :=
  ∀ f : Record V → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
    (∫ x, occupied o f x ∂ν) = l * ∫ x, birthTest N o f x ∂ν

theorem DrawLimit.db (h : DrawLimit G v g R p π φ ν)
    (hφ : Tendsto φ atTop atTop) (hl : Tendsto (v ∘ φ) atTop (𝓝 l))
    (hπ : ∀ i a, Covers N (G i) (π i a)) (hu : ∀ᶠ i in atTop, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hv : ∀ i, 0 < v i ∧ v i ≤ 1.05)
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => v i) (R i)/(n i:ℝ)) atTop (𝓝 0)) :
    ContinuousDB N o ν l := by
  intro f hf hb
  have h₁ := h _ (continuous_occupied o hf)
  have h₂ := hl.mul (h _ (continuous_birthTest N o hf))
  have h₃ := (he.comp hφ).const_mul (4.1:ℝ)
  rw [mul_zero] at h₃
  suffices (∫ x, occupied o f x ∂ν) - l * (∫ x, birthTest N o f x ∂ν) = 0 from
    sub_eq_zero.mp this
  apply sq_eq_zero_iff.mp
  refine le_antisymm (le_of_tendsto_of_tendsto ((h₁.sub h₂).pow 2) h₃ ?_) (sq_nonneg _)
  filter_upwards [hφ.eventually hu] with i hi
  exact db_draw (hπ _) (hv _).1 (hv _).2 (hp _) (hR _) hi (g _) f hb
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.db