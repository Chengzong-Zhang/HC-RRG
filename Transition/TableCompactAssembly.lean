import Transition.TableRandomCover
import Transition.GeometryVacancyFineNearRegular
import Transition.SmallActivityBridgeEdge

namespace Transition.Table

open Classical P8Hardcore Finset Filter Band Empirical Address MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
open Bridge Local

/-- The limiting tree inequality is applied to the actual table law.
Balance concerns sums over the two orientations of legal edges. -/
def ExcludesMarkedTree (d : ℕ) : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (T : SimpleGraph V) (N : V → Fin d → V)
      (o : V) (ν : Measure (Record V)) (B : ℝ) (y : ℕ → ℝ),
    T.IsTree → TreePorts T N → (∀ j, (T.neighborSet j).ncard = d) →
    Counterexample T N o ν (WeakSpectral.cost d) B y →
    1/(2*(d:ℝ)) ≤ y 0 → y 0 ≤ 1.05 →
    TreeGibbs T (ν.map spins) (y 0) → TreeMarkovLaw T d (ν.map spins) (y 0) →
    Balanced N o ν → False

theorem no_badLimit_of_markedTree {d : ℕ} (h : ExcludesMarkedTree d) : ¬ BadLimit d := by
  rintro ⟨V, hV, hi, T, N, o, ν, B, y, ht, hN, hd, hw, hlo, hhi, hgibbs, hm,
    n, G, v, π, f, R, ψ, hn, hn', hreg, hv, hG, hbad, hπ, ho, hu, hp, hψ, hlim⟩
  letI := hV
  letI := hi
  exact h V T N o ν B y ht hN hd hw hlo hhi hgibbs hm (hlim.balanced hπ hu)

theorem lower_of_three_sqrt {m d : ℕ} {G : Graph m}
    (h : Lower G (3 * Real.sqrt d)) : Lower G (WeakSpectral.cost d) := by
  have hdis : Real.sqrt d ≤ WeakSpectral.discrepancy d := by
    unfold WeakSpectral.discrepancy
    linarith only [Real.sqrt_nonneg (4000 * (d : ℝ) * L d * Real.sqrt d)]
  have hr : 1 ≤ 2 * (WeakSpectral.radius d : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (WeakSpectral.radius d)]
  have hb : 3 * Real.sqrt d ≤ WeakSpectral.cost d := by
    unfold WeakSpectral.cost
    have hc := mul_le_mul (mul_le_mul_of_nonneg_left hdis (by norm_num : (0 : ℝ) ≤ 16)) hr
      (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg (by norm_num) ((Real.sqrt_nonneg (d : ℝ)).trans hdis))
    linarith only [hc, Real.sqrt_nonneg (d : ℝ),
      show 0 ≤ 4 * (d : ℝ) / 2 ^ WeakSpectral.radius d by positivity]
  intro f
  exact (neg_le_neg (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _))).trans (h f)

section StableSpin

attribute [local instance high] Small.stateFintype

variable {q : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {k : ℕ → Option ℕ} {l : ℝ}

/-- The second version of §14.1 uses an assumed spin limit under the
envelope of the field itself. The table law is sampled with finite
restrictions of the real covering permutations. -/
theorem diffuse_of_homogeneous_spin (hd : 3 ≤ q + 1) (hmarked : ExcludesMarkedTree (q + 1))
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hdeg : ∀ i, DegreeLE (G i) (q + 1))
    (hG : ∀ᶠ i in atTop, Lower (G i) (WeakSpectral.cost (q + 1)))
    (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
    (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hv : ∀ i, 1/(2*((q+1:ℕ):ℝ)) ≤ v i ∧ v i ≤ 1.05) (hl : Tendsto v atTop (𝓝 l))
    (henv : Envelope n G v R) (hk : IncreasingCut k)
    {μ : Measure (Address q → Bool)} [IsProbabilityMeasure μ]
    (hGibbs : TreeGibbs (tree q) μ l) (hMarkov : TreeMarkovLaw (tree q) (q + 1) μ l)
    (hspin : ∀ (S : Finset (Address q)) (x : ↑S → Bool),
      InTiltProbability G v R
        (fun i X => (fullyRandomCover (hn i) (ρ i) (hρ i) (ho i)
          (fun j => decide (j ∈ X.val))).freq S x)
        (μ.real {w | readSpin S w = x})) :
    DiffuseLower n G v R k := by
  let a : ℝ := 1/(2*((q+1:ℕ):ℝ))
  have hd' : (1 : ℝ) ≤ ((q+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos q
  have ha : 0 < a := by unfold a; positivity
  have hv' : ∀ᶠ i in atTop, DegreeLE (G i) (q + 1) ∧ a ≤ v i ∧ v i ≤ 1.05 :=
    Eventually.of_forall fun i => ⟨hdeg i, hv i⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨f, M, φ, y, hc⟩ := extract_bad hd ha hn' hv' hk henv h
  obtain ⟨S, hS⟩ := coverSeed_exhaustion q
  let W i := CoverSeed (S i) (n i)
  letI (i : ℕ) : Fintype (W i) := inferInstanceAs (Fintype (CoverSeed (S i) (n i)))
  let p i (w : W i) := finiteCoverWeight w
  let π i (w : W i) := finiteCoverProj (ρ i) w
  have hN : TreePorts (tree q) (neighbor (q := q)) :=
    ⟨neighbor_adj, neighbor_injective, neighbor_onto⟩
  have hπ (i : ℕ) (w : W i) : Covers neighbor (G i) (π i w) :=
    finiteCover_covers (R := S i) (ρ i) (hρ i) w
  have hu i : Uniform (p i) (π i) root := finiteCover_uniform (ρ i) (ho i)
  have hp i : IsProbability (p i) := finiteCover_probability (R := S i) (hn i)
  obtain ⟨ψ, hψ, ν, hlim, hnorm, hly, hw⟩ := obstruction_limit
    (W := W) (p := p) (π := π) hn ha hv hdeg hG (isTree q).1 hN hπ hu hp hbad henv hc
  have hψ' := hψ.tendsto_atTop
  have hyl : y 0 = l := tendsto_nhds_unique hly (hl.comp hψ')
  letI := hw.probability
  letI : Infinite (Address q) := address_infinite (by omega)
  have hSpins : ν.map spins = μ := by
    apply finiteCover_limit_spins (n := n ∘ ψ) (G := fun i => G (ψ i)) (v := v ∘ ψ)
      (g := fun i => f (ψ i)) (R := fun i => R (ψ i)) (S := S ∘ ψ)
      (fun A => hψ'.eventually (hS A)) (fun i => hn (ψ i)) (fun i => ha.trans_le (hv (ψ i)).1)
      (fun i => ρ (ψ i)) (fun i => hρ (ψ i)) (fun i => ho (ψ i)) ?_ ?_ hlim
    · simpa only [Small.stateFintype_eq] using hnorm
    · intro A x ε hε
      exact (hspin A x ε hε).comp hψ'
  have hlow : a ≤ y 0 := ge_of_tendsto hly (Eventually.of_forall fun i => (hv (ψ i)).1)
  have hhigh : y 0 ≤ 1.05 := le_of_tendsto hly (Eventually.of_forall fun i => (hv (ψ i)).2)
  exact hmarked (Address q) (tree q) neighbor root ν _ y
    (isTree q) hN regular hw hlow hhigh (by rwa [hSpins, hyl]) (by rwa [hSpins, hyl])
    (hlim.balanced hπ hu)

theorem compact_of_homogeneous_spin (hd : 3 ≤ q + 1) (hmarked : ExcludesMarkedTree (q + 1))
    (hn : ∀ i, 0 < n i) (hn' : Tendsto n atTop atTop)
    (hdeg : ∀ i, DegreeLE (G i) (q + 1)) (hh : RandomMark.Hosts n G)
    (hG : ∀ᶠ i in atTop, Lower (G i) (WeakSpectral.cost (q + 1)))
    (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
    (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hv : ∀ i, 1/(2*((q+1:ℕ):ℝ)) ≤ v i ∧ v i ≤ 1.05) (hl : Tendsto v atTop (𝓝 l))
    (hg : Closing.UnitAngular n G v g) (hk : IncreasingCut k)
    {μ : Measure (Address q → Bool)} [IsProbabilityMeasure μ]
    (hGibbs : TreeGibbs (tree q) μ l) (hMarkov : TreeMarkovLaw (tree q) (q + 1) μ l)
    (hspin : ∀ (S : Finset (Address q)) (x : ↑S → Bool),
      InTiltProbability G v (angularRad G v g)
        (fun i X => (fullyRandomCover (hn i) (ρ i) (hρ i) (ho i)
          (fun j => decide (j ∈ X.val))).freq S x)
        (μ.real {w | readSpin S w = x})) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      Angle.trunc (G i) (RandomMark.uniform n v i) (g i) (k i) ≥ c := by
  let a : ℝ := 1/(2*((q+1:ℕ):ℝ))
  have hd' : (1 : ℝ) ≤ ((q+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos q
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by linarith only [hd'] : 0 < 2*((q+1:ℕ):ℝ))).mpr
    (by linarith only [hd'])
  exact compact_of_diffuse hd ha ha' hh (Eventually.of_forall fun i => ⟨hdeg i, hv i⟩) hg hk
    (diffuse_of_homogeneous_spin hd hmarked hn hn' hdeg hG ρ hρ ho hbad hv hl
      (rad_envelope hg) hk hGibbs hMarkov hspin)

end StableSpin
end
end Transition.Table

#print axioms Transition.Table.no_badLimit_of_markedTree
#print axioms Transition.Table.compact_of_homogeneous_spin
