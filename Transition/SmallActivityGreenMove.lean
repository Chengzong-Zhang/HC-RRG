import Transition.SmallActivityGreenFiber
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
variable {T W : Type} [Fintype T] (A : SimpleGraph W) (e : V → W) (r : T ≃ V)

def BoundBy (m : V → V → ℝ) : Prop :=
  ∀ (a b : V → ℝ) (f g : State G → ℝ), control G a f → control G b g →
    |cov G u f g| ≤ bil m a b

def move (m : T → T → ℝ) (i j : V) := m (r.symm i) (r.symm j)

theorem move_certified {K θ : ℝ} {m : T → T → ℝ}
    (h : Certified A (e ∘ r) m K θ) :
    Certified A e (move r m) K θ := by
  refine ⟨fun i j => h.1 _ _,fun i j => h.2.1 _ _,?_⟩
  intro k a
  have he : (∑ i, a i ^ 2) = ∑ i, (a (r i))^2 :=
    (Fintype.sum_equiv r _ _ fun _ => rfl).symm
  rw [he]
  refine le_trans (le_of_eq ?_) (h.2.2 k (a ∘ r))
  symm
  refine Fintype.sum_equiv r _ _ fun i => ?_
  dsimp only
  apply congrArg (fun x : ℝ => x ^ 2)
  exact Fintype.sum_equiv r _ _ fun j => by simp [tail,move]

theorem move_bil (m : T → T → ℝ) (a b : V → ℝ) :
    bil (move r m) a b = bil m (a ∘ r) (b ∘ r) := by
  symm
  exact Fintype.sum_equiv r _ _ fun i => Fintype.sum_equiv r _ _ fun j => by simp [move]

omit [Fintype V] [Fintype T] in
theorem move_control {a : V → ℝ} {f : State G → ℝ}
    (hf : control G a f) : control (G.comap r) (a ∘ r) (f ∘ pushState G r) := by
  intro i X
  by_cases hi : Available (G.comap r) X i
  · let Y := insertState (G.comap r) X i hi
    have hy : r i ∈ (pushState G r Y).val := (push_mem G r Y i).mpr (mem_insert_self _ _)
    have he : insert (r i) (pushState G r X).val = (pushState G r Y).val := by
      rw [← show eraseState G (pushState G r Y) (r i) = pushState G r X from
        (push_erase G r Y i).symm.trans (congrArg _ (eraseState_insert _ i X hi))]
      exact insert_erase hy
    have ha : Available G (pushState G r X) (r i) :=
      ⟨fun h => hi.1 ((push_mem G r X i).mp h),by rw [he];exact (pushState G r Y).property⟩
    have hh := hf (r i) (pushState G r X)
    rw [birthGradient,dif_pos ha,show insertState G (pushState G r X) (r i) ha =
      pushState G r Y from Subtype.ext he] at hh
    rw [birthGradient,dif_pos hi]
    exact hh
  rw [birthGradient,dif_neg hi,abs_zero]
  exact (abs_nonneg _).trans (hf _ (emptyState G))

theorem move_bound {m : T → T → ℝ}
    (h : BoundBy (G.comap r) (u ∘ r) m) :
    BoundBy G u (move r m) := by
  intro a b f g hf hg
  rw [move_bil,cov,← push_mean G r u,← push_mean G r u f,← push_mean G r u g]
  exact h _ _ _ _ (move_control G r hf) (move_control G r hg)
end
end Transition.Green
#print axioms Transition.Green.move_certified
#print axioms Transition.Green.move_bound