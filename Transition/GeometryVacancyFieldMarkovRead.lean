import Transition.GeometryVacancyFieldMarkovFinite
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}
variable {w : V} {b : Forward N} {hl : 0 ≤ l} {φ : ℕ → ℕ}

def OtherSide (b : Forward N) (w : V) (i : Fin d) (S : Finset V) :=
  ∀ z ∈ S, z = w ∨ ∃ j, j ≠ i ∧ ∃ r, z ∈ b.sites r w j

def Seen (b : Forward N) (w : V) (i : Fin d) (S : Finset V) (r : ℕ) :=
  ∀ z ∈ S, z = w ∨ ∃ j, j ≠ i ∧ z ∈ b.sites r w j

theorem sites_inc (b : Forward N) (w : V) (i : Fin d) (k : ℕ) :
    b.sites k w i ⊆ b.sites (k+1) w i := by
  induction k generalizing w i with
  | zero => simp [Forward.sites]
  | succ k ih =>
    rw [Forward.sites,Forward.sites]
    apply insert_subset_insert
    intro z hz
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨j,hj,ih _ _ hz⟩

theorem OtherSide.seen {i : Fin d} {S : Finset V} (h : OtherSide b w i S) :
    ∀ᶠ k in atTop, Seen b w i S (k+2) := by
  unfold Seen
  apply (eventually_all_finset S).mpr
  intro z hz
  rcases h z hz with rfl|⟨j,hj,r,hr⟩
  · exact Eventually.of_forall fun _ => Or.inl rfl
  filter_upwards [eventually_ge_atTop r] with k hk
  have hm : Monotone (fun k => b.sites k w j) := monotone_nat_of_le_succ (sites_inc b w j)
  exact Or.inr ⟨j,hj,show z ∈ b.sites (k+2) w j from (show b.sites r w j ⊆ b.sites (k+2) w j from hm (by omega : r ≤ k+2)) hr⟩

def fullSpin (ht : TreeShape b) (w : V) (k : ℕ) (y : BallState d (depthType d k)) :=
  fillSpin _ ((ht.encode w k).symm y)

theorem full_read (ht : TreeShape b) (w : V) (k : ℕ) (y : BallState d (depthType d k)) :
    b.obs w k (fullSpin ht w k y) = y := (ht.encode w k).apply_symm_apply _

theorem Seen.factor {i : Fin d} {S : Finset V} {k : ℕ} (h : Seen b w i S (k+2))
    (ht : TreeShape b) (f : (↑S → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∃ g : BallState d (depthType d k) → ℝ, OtherBranches i g ∧
      (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ ∀ ω, g (b.obs w k ω) = f (readSpin S ω) := by
  have he (ω τ : V → Bool) (hr : (b.obs w k ω).1 = (b.obs w k τ).1)
      (hj : ∀ j, j ≠ i → (b.obs w k ω).2 j = (b.obs w k τ).2 j) :
      readSpin S ω = readSpin S τ := by
    funext z
    change ω z = τ z
    rcases h z z.property with hz|⟨j,hj',hz⟩
    · rw [hz]
      exact hr
    · exact (b.obs_eq ω τ (k+2) w j).mp (hj j hj') _ hz
  refine ⟨fun y => f (readSpin S (fullSpin ht w k y)),?_,fun _ => hf _,?_⟩
  · intro x y h₀ h₁
    exact congrArg f (he _ _ (by rwa [full_read,full_read]) (by rwa [full_read,full_read]))
  · intro ω
    exact congrArg f (he _ _ (by rw [full_read]) (by rw [full_read]; exact fun _ _ => rfl))

end
end Transition.Field
#print axioms Transition.Field.Seen.factor


