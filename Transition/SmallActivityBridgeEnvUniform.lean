import Transition.SmallActivityBridgeEnvSemantic
import Transition.SmallActivityBridgeEnvRate
import Transition.SmallActivityBridgeEnvStar
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory Band TreeLaw SimpleGraph
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {μ : Measure (V → Bool)} {l p q : ℝ}
namespace Env

def extendBits (S : Finset V) (y : ↑S → Bool) : V → Bool :=
  fun v => if h : v ∈ S then y ⟨v,h⟩ else false

theorem read_extend (S : Finset V) (y : ↑S → Bool) : readSpin S (extendBits S y) = y := by
  funext j
  simp [readSpin,extendBits,j.property]

def Reads (S : Finset V) (g : (V → Bool) → ℝ) :=
  ∀ s t, (∀ j ∈ S, s j = t j) → g s = g t

variable [IsProbabilityMeasure μ]

theorem expand_root {S : Finset V} (ho : o ∉ S)
    {f : (V → Bool) → ℝ} (hf : Reads (insert o S) f) :
    (∫ s, f s ∂μ) = ∑ y : ↑S → Bool,
      (μ.real (atRoot S o (extendBits S y) true)*f (Function.update (extendBits S y) o true) +
       μ.real (atRoot S o (extendBits S y) false)*f (Function.update (extendBits S y) o false)) := by
  let x := extendBits S
  let D (y : ↑S → Bool) (b : Bool) := atRoot S o (x y) b
  let W (y : ↑S → Bool) (b : Bool) := D y b |>.indicator
    (fun _ => f (Function.update (x y) o b))
  have hD (y : ↑S → Bool) (b : Bool) : MeasurableSet (D y b) := by
    unfold D atRoot
    rw [event_read]
    exact read_measurable _ _
  have hi (y b) : Integrable (W y b) μ :=
    (integrable_const _).indicator (hD y b)
  have hd (s y b) : s ∈ D y b ↔ s o = b ∧ readSpin S s = y := by
    unfold D x
    rw [atRoot_eq ho,event_read,read_extend]
    rfl
  have he : f = fun s => ∑ y, (W y true s + W y false s) := by
    funext s
    rw [sum_eq_single (readSpin S s)]
    · have ht := hf s (Function.update (x (readSpin S s)) o (s o)) (fun j hj => by
        rcases mem_insert.mp hj with rfl|h
        · rw [Function.update_self]
        have hj' : j ≠ o := fun e => ho (e ▸ h)
        rw [Function.update_of_ne hj']
        exact (congrFun (read_extend S (readSpin S s)) ⟨j,h⟩).symm)
      cases h : s o <;> simp only [h] at ht <;> simp [W,Set.indicator,hd,h,ht]
    · intro y _ hy
      simp [W,Set.indicator,hd,Ne.symm hy]
    · simp
  conv_lhs => rw [he]
  change (∫ s, ∑ i, (W i true + W i false) s ∂μ) = _
  rw [integral_finset_sum _ (fun i _ => (hi i true).add (hi i false))]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_add' (hi y true) (hi y false)]
  unfold W
  rw [integral_indicator (hD _ _),integral_indicator (hD _ _),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul]
  <;> rfl

theorem resample_reads {S : Finset V} (hs : star N o ⊆ S)
    {f : (V → Bool) → ℝ} (hf : Reads (insert o S) f) :
    Reads (insert o S) (resample N l o f) := by
  intro s t he
  have hr (b : Bool) : f (Function.update s o b) = f (Function.update t o b) := by
    apply hf
    intro j hj
    by_cases h : j = o
    · subst j;simp
    rw [Function.update_of_ne h,Function.update_of_ne h,he j hj]
  have ha : available N o s = available N o t :=
    propext (forall_congr' fun j => by rw [he _ (mem_insert_of_mem (hs (in_star N o j)))])
  rw [resample,resample,hr,hr,ha]

theorem markov_gibbs (hd : 0 < d) (hN : TreePorts T N) (ht : T.IsTree)
    (hl : 0 < l) (hm : TreeMarkovLaw T d μ l) : TreeGibbs T μ l := by
  apply CylinderSite.tree_gibbs (N:=N) _ hl.le hN ht
  intro o A F _
  let S := star N o ∪ A.erase o
  have hs : star N o ⊆ S := subset_union_left
  have ho : o ∉ S := by simp [S,star_ne hN]
  have hf : Reads (insert o S) (F ∘ readSpin A) := by
    intro s t he
    apply congrArg F
    funext j
    apply he
    by_cases h : j.val = o
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨h,j.property⟩))
  change (∫ s, (F ∘ readSpin A) s ∂μ) = _
  rw [expand_root ho hf,expand_root ho (resample_reads hs hf)]
  refine sum_congr rfl fun y _ => ?_
  have ha (b : Bool) : available N o (Function.update (extendBits S y) o b) =
      available N o (extendBits S y) := propext
    (forall_congr' fun j => by rw [Function.update_of_ne (hN.adj o j).ne.symm])
  rw [balance hd hN ht hl hm o S hs ho]
  simp only [resample,Function.update_idem,ha]
  by_cases h : available N o (extendBits S y) <;> simp [h] <;> field_simp <;> ring <;> simp

def At132 (d : ℕ) (ε : ℝ) : Prop :=
    ∀ {V Ω : Type} [MeasurableSpace Ω] (T : SimpleGraph V)
      (N : V → Fin d → V) (o : V) (σ : Measure (V → Bool)) [IsProbabilityMeasure σ]
      (ρ : Measure Ω) [IsProbabilityMeasure ρ] (τ : (T ≃g T) → Ω → Ω) (l : ℝ),
    T.IsTree → TreePorts T N → (∀ v, (T.neighborSet v).ncard = d) →
    0 < l → l ≤ 1.05 → TreeMarkovLaw T d σ l →
    (∀ e, MeasurePreserving (τ e) ρ ρ) →
    (∀ m : V → Ω → ℝ, (∀ i, Measurable (m i)) → (∀ i, MemLp (m i) 2 ρ) →
      (∀ (e : T ≃g T) i, ∀ᵐ ω ∂ρ, m (e i) (τ e ω) = m i ω) →
      -(3*Real.sqrt d * ∫ ω, (m o ω)^2 ∂ρ) ≤ ∑ j, ∫ ω, m o ω * m (N o j) ω ∂ρ) →
    ∀ g : V → (Ω × (V → Bool)) → ℝ,
    (∀ i, Measurable (zeroExtend N g i)) →
    (∀ i, MemLp (g i) 2 (conditioned N ρ σ i)) →
    (∀ (e : T ≃g T) i, ∀ᵐ x ∂ρ.prod σ,
      zeroExtend N g (e i) (τ e x.1, x.2 ∘ e.symm) = zeroExtend N g i x) →
    Summable (DirichletSite T N ρ σ l g o) →
      let p := σ.real {x | x o = true}
      let μ := conditioned N ρ σ o
      let E := p * ∫ x, (zeroExtend N g o x)^2 ∂μ
      let H := p * ∑' z, DirichletSite T N ρ σ l g o z
      let K := (1+l)*E + H +
        p*l*(∑ i, ∫ x, zeroExtend N g o x * zeroExtend N g (N o i) x ∂μ)
      IsProbabilityMeasure μ ∧
      (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H) ≤ K ∧
      (E+H)/4 ≤ (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H)

def Uniform132 : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ d, 0 < r d ∧ r d ≤ 1/100) ∧
    ∀ᶠ d in atTop, At132 d (r d)

theorem theorem132_uniform : Uniform132 := by
  apply uniform_rate (P:=At132)
  intro ε hp he
  filter_upwards [theorem132_semantic ε hp he,eventually_gt_atTop (0:ℕ)] with d h hd
  intro V Ω _ T N o σ _ ρ _ τ l ht hN hreg hl hu hm
  haveI := BranchHeap.ports_countable hN ht.1
  exact h T N o σ ρ τ l ht hN hreg hl hu (markov_gibbs hd hN ht hl hm) hm
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.markov_gibbs
#print axioms Transition.Table.Env.theorem132_uniform