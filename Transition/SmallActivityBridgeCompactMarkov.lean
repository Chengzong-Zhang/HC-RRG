import Transition.SmallActivityBridgeSpinLimit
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
open Bridge
variable {T : SimpleGraph V} {C κ s b : ℝ} {A : ∀ m, Graph m → Prop}

def Window (d : ℕ) (κ b l : ℝ) :=
  1/(2*(d:ℝ)) ≤ l ∧ l ≤ 1.05 ∧ l ≤ Real.exp (b-(d:ℝ)^(-κ))

structure MarkovObstruction (T : SimpleGraph V) (N : V → Fin d → V) (o : V)
    (ν : Measure (Record V)) (C B κ b : ℝ) (y : ℕ → ℝ) : Prop
    extends Counterexample T N o ν C B y where
  activity : Window d κ b (y 0)
  gibbs : TreeGibbs T (ν.map spins) (y 0)
  markov : TreeMarkovLaw T d (ν.map spins) (y 0)

theorem compact_or_markov [Countable V] [Infinite V]
    (hd : 3 ≤ d) (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hdeg : ∀ i, DegreeLE (G i) d) (hT : T.IsTree)
    (hN : TreePorts T N) (hu : ∀ i, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hh : RandomMark.Hosts n G) (hG : ∀ᶠ i in atTop, Lower (G i) C)
    (hr : Rigid61 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)
    (hs : Scale d s) (hb : Turn d s b)
    (hv : ∀ i, Window d κ b (v i)) :
    AllCuts n G v ∨ ∃ B y ν, MarkovObstruction T N o ν C B κ b y ∧
      ∃ g R ψ, StrictMono ψ ∧ DrawLimit G v g R p π ψ ν := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  let a := 1/(2*(d:ℝ))
  have ha : 0 < a := div_pos zero_lt_one (by linarith only [hd'])
  have ha' : a ≤ 1 := (div_le_one (by linarith only [hd'] : 0 < 2*(d:ℝ))).mpr (by linarith)
  have hv' (i) : a ≤ v i ∧ v i ≤ 1.05 := ⟨(hv i).1,(hv i).2.1⟩
  rcases compact_or_obstruction hd ha ha' hn' hh
    (Eventually.of_forall fun i => ⟨hdeg i,hv' i⟩) with h | ⟨R,k,g,M,φ,y,hR,_,ho⟩
  · exact Or.inl h
  obtain ⟨ψ,hψ,ν,hν,hR',hl,hw⟩ := obstruction_limit hn ha hv' hdeg hG hT.1 hN hπ hu hp hbad hR ho
  have hψ' := hψ.tendsto_atTop
  have hlo := ge_of_tendsto hl (Eventually.of_forall fun i => (hv (ψ i)).1)
  have hhi := le_of_tendsto hl (Eventually.of_forall fun i => (hv (ψ i)).2.2)
  letI := hw.probability
  have hh' := DrawLimit.markov (n:=n ∘ ψ) (G:=fun i => G (ψ i)) (v:=v ∘ ψ)
    (W:=fun i => W (ψ i)) (p:=fun i => p (ψ i)) (π:=fun i => π (ψ i))
    (R:=fun i => R (ψ i)) (g:=fun i => g (ψ i)) (ν:=ν) hν (fun i => hn _)
    (hn'.comp hψ') (fun i => hdeg _) hT hN (fun i => hu _) (fun i => hp _)
    (fun i => hπ _) (fun r => (hbad r).comp hψ')
    (fun i => ha.trans_le (hv' _).1) hl hR' (hR.2.comp hψ') hr (hψ'.eventually hg)
    ht hs hb hlo hhi
  exact Or.inr ⟨_,y,ν,⟨hw,⟨hlo,le_of_tendsto hl (Eventually.of_forall
    fun i => (hv (ψ i)).2.1),hhi⟩,hh'.1,hh'.2⟩,g,R,ψ,hψ,hν⟩
end
end Transition.Table
#print axioms Transition.Table.compact_or_markov