import Transition.SmallActivityBridgeEnvReroot
import Transition.SmallActivityBridgeEnvWitness
import Transition.BranchHeapSingleGap
namespace Transition.Table.Env
noncomputable section
open Classical Finset Filter MeasureTheory SimpleGraph Function Band Empirical BranchHeap Real
open scoped ENNReal Topology
set_option maxHeartbeats 1400000

theorem ratio_unique {b : ℕ} {q p l : ℝ} (hl : 0 ≤ l) (hq : 0 < q) (hu : q < 1)
    (hp : 0 < p) (hp' : p < 1) (h : q/(1-q) = l*(1-q)^b)
    (k : p/(1-p) = l*(1-p)^b) : q = p := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : y < 1)
      (he : x/(1-x) = l*(1-x)^b) (hf : y/(1-y) = l*(1-y)^b) : y ≤ x := by
    by_contra! hxy
    have ha := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_pos.mpr hy).le (sub_le_sub_left hxy.le 1) b) hl
    rw [← he,← hf,div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr (hxy.trans hy))] at ha
    linarith
  exact le_antisymm (aux p q hp hu k h) (aux q p hq hp' h k)

theorem canonical_law (b : ℕ) {l : ℝ} (hl : 0 < l) :
    ∃ μ : Measure (Address b → Bool), IsProbabilityMeasure μ ∧
      TreeGibbs (Address.tree b) μ l ∧ TreeMarkovLaw (Address.tree b) (b+1) μ l := by
  obtain ⟨μ,hμ,hm⟩ := Broadcast.exists_law (Address.isTree b) (Nat.succ_pos b) hl
  obtain ⟨N,hN⟩ := regular_tree_ports (G:=Address.tree b) (Nat.succ_pos b) Address.regular
  exact ⟨μ,hμ,markov_gibbs (Nat.succ_pos b) hN (Address.isTree b) hl hm,hm⟩

def Complete131 (b : ℕ) (ε : ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → l ≤ 1.05 →
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ q/(1-q) = l*(1-q)^b) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q/(1-q) = l*(1-q)^b →
      GapConclusion b l q ∧
      (l < 1/(log (b+1))^2 → ProductConclusion b l q 4) ∧
      (1/(log (b+1))^2 ≤ l → ProductConclusion b l q ((1+ε)/log (b+1)))

def Uniform131Complete : Prop :=
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ b, 0 < r b ∧ r b ≤ 1/100) ∧
      ∀ᶠ b in atTop, Complete131 b (r b)

theorem lemma131_complete : Uniform131Complete := by
  apply uniform_rate (P:=Complete131)
  intro ε hε _
  obtain ⟨B,hB⟩ := lemma131_spin_semantic_proved ε hε
  obtain ⟨C,hC⟩ := eq_ef_gap_proved
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop C] with b hb hc
  intro l hl hu
  obtain ⟨μ,hμ,hg,hm⟩ := canonical_law b hl
  obtain ⟨p,hp,hp',he,hr⟩ := hB b hb l hl hu _ μ (Address.isTree b) Address.regular hg hm
  obtain ⟨z,hz,hz',hf,hk⟩ := hC b hc l hl hu _ μ (Address.isTree b) Address.regular hg hm
  refine ⟨⟨p,hp,hp',he⟩,fun q hq hq' h => ?_⟩
  rw [ratio_unique hl.le hq hq' hp hp' h he]
  rw [ratio_unique hl.le hz hz' hp hp' hf he] at hk
  exact ⟨hk,hr⟩

def Inhabited132 : Prop :=
    ∀ᶠ b : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ 1.05 →
      let T := Address.tree b
      let ρ : Measure Unit := Measure.dirac ()
      let τ := fun _ : T ≃g T => @id Unit
      let g := unitField Unit (Address b)
      let o : Address b := Address.root
      ∃ (N : Address b → Fin (b+1) → Address b) (σ : Measure (Address b → Bool)),
        TreePorts T N ∧ IsProbabilityMeasure σ ∧ TreeMarkovLaw T (b+1) σ l ∧
        Environment ρ τ ∧ Adjacency ρ τ N o ∧
        (∀ i, Measurable (zeroExtend N g i)) ∧
        (∀ i, MemLp (g i) 2 (conditioned N ρ σ i)) ∧
        Equivariant ρ σ τ (zeroExtend N g) ∧ Summable (DirichletSite T N ρ σ l g o) ∧
        (∀ z, DirichletSite T N ρ σ l g o z = 0) ∧
        0 < occupation σ o * ∫ x, (zeroExtend N g o x)^2 ∂conditioned N ρ σ o

theorem theorem132_inhabited : Inhabited132 := by
  filter_upwards [eventually_ge_atTop 2] with b hb
  intro l hl _ T ρ τ g o
  obtain ⟨σ,hσ,_,hm⟩ := canonical_law b hl
  obtain ⟨N,hN⟩ := regular_tree_ports (G:=Address.tree b) (Nat.succ_pos b) Address.regular
  obtain ⟨hρ,hA,hg,hL,hE,hD,hP⟩ :=
    unit_positive (Address.isTree b) hN (by omega) hl hm (Measure.dirac ()) o
  exact ⟨N,σ,hN,hσ,hm,hρ,hA,hg,hL,hE,hD,fun z => unit_zero hN o z,hP⟩

end
end Transition.Table.Env
#print axioms Transition.Table.Env.lemma131_complete
#print axioms Transition.Table.Env.theorem132_inhabited
