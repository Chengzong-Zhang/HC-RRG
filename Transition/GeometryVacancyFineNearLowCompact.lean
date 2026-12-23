import Transition.GeometryVacancyFineNearLowSpin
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


structure HighObstruction (T : SimpleGraph V) (N : V → Fin d → V) (o : V)
    (ν : Measure (Record V)) (C B : ℝ) (y : ℕ → ℝ) : Prop
    extends Counterexample T N o ν C B y where
  activity : 1 ≤ y 0 ∧ y 0 ≤ 1.05
  gibbs : TreeGibbs T (ν.map spins) (y 0)
  markov : TreeMarkovLaw T d (ν.map spins) (y 0)

theorem compact_or_high [Countable V] [Infinite V]
    (hd : 3 ≤ d) (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hdeg : ∀ i, DegreeLE (G i) d) (hT : T.IsTree)
    (hN : TreePorts T N) (hu : ∀ i, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hh : RandomMark.Hosts n G) (hG : ∀ᶠ i in atTop, Lower (G i) C)
    (hr : Profile62 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)

    (hs : Scale d s) (hk : (d:ℝ)^(-2*κ) ≤ 0.2)
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 1.05)
    (hg₀ : Closing.UnitAngular n G v g)
    (hlow : ∀ i, Low d (angularRad G v g i)) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ K (G i) (RandomMark.uniform n v i) (g i)) ∨
    ∃ B y ν, HighObstruction T N o ν C B y ∧
      ∃ f ψ, StrictMono ψ ∧ DrawLimit G v f (angularRad G v g) p π ψ ν := by
  let R := angularRad G v g
  let k := fun _ : ℕ => (none : Option ℕ)
  have ht' : IncreasingCut k := fun _ => Eventually.of_forall fun _ _ h => by contradiction
  have hR : Envelope n G v R := rad_envelope hg₀
  have hv' := Eventually.of_forall (f:=atTop) fun i => And.intro (hdeg i) (hv i)
  by_cases he : DiffuseLower n G v R k
  · exact Or.inl (compact_of_diffuse hd zero_lt_one le_rfl hh hv' hg₀ ht' he)
  obtain ⟨f,M,φ,y,ho⟩ := extract_bad hd zero_lt_one hn' hv' ht' hR he
  obtain ⟨ψ,hψ,ν,hν,hR',hl,hw⟩ := obstruction_limit hn zero_lt_one hv hdeg hG hT.1 hN hπ hu hp hbad hR ho
  have hψ' := hψ.tendsto_atTop
  have hlo := ge_of_tendsto hl (Eventually.of_forall fun i => (hv (ψ i)).1)
  have hhi := le_of_tendsto hl (Eventually.of_forall fun i => (hv (ψ i)).2)
  letI := hw.probability
  have hh' := DrawLimit.low_markov (n:=n ∘ ψ) (G:=fun i => G (ψ i)) (v:=v ∘ ψ)
    (W:=fun i => W (ψ i)) (p:=fun i => p (ψ i)) (π:=fun i => π (ψ i))
    (R:=fun i => R (ψ i)) (g:=fun i => f (ψ i)) (ν:=ν) hν (fun i => hn _)
    (hn'.comp hψ') (fun i => hdeg _) hT hN (fun i => hu _) (fun i => hp _)
    (fun i => hπ _) (fun r => (hbad r).comp hψ')
    (fun i => zero_lt_one.trans_le (hv _).1) hl hR' (hR.2.comp hψ') hr (hψ'.eventually hg)
    ht hs (by omega) hk hlo hhi (fun i => hlow _)

  exact Or.inr ⟨_,y,ν,⟨hw,⟨hlo,hhi⟩,hh'.1,hh'.2⟩,f,ψ,hψ,hν⟩
end
end Transition.Table
#print axioms Transition.Table.compact_or_high
