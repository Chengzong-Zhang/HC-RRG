import Transition.SmallActivityFiniteLocal
import Transition.SmallActivityRelabel

namespace Transition.Local
open P8Hardcore
noncomputable section
open Classical
set_option maxHeartbeats 750000

theorem uniform_lsi {d : ℕ} {a : ℝ} (hd : 3 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ UniformLSI d a C := by
  obtain ⟨C,hC,h⟩ := local_fin hd ha ha'
  refine ⟨C,hC,?_⟩
  intro V hV G hdeg hs u hu
  let e := (Fintype.equivFin V).symm
  exact push_lsi G e u (fun i => ha.trans_le (hu i).1)
    (h _ _ (degree_comap G e e.injective hdeg) (cycle_comap G e e.injective hs)
      (u ∘ e) (fun i => hu (e i)))

/-- The forms are extended by zero off the legal births. -/
def LocalBounds {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (C γ : ℝ) : Prop :=
  (∀ f : State G → ℝ,
    phiEnt (hardCore G u) (fun X => (f X)^2) ≤ C * E G u (birthGradient G f)) ∧
  (∀ g : Field G, Legal G g → γ * E G u g ≤ K G u g)

theorem uniform_bounds {d : ℕ} {a : ℝ} (hd : 3 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DegreeLE G d → SingleCycle G →
      ∀ u : V → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) → LocalBounds G u C γ := by
  obtain ⟨C,hC,h⟩ := uniform_lsi hd ha ha'
  refine ⟨C,fullConstant C,hC,fullConstant_pos hC,?_⟩
  intro V hV G hdeg hs u hu
  obtain ⟨hl,hk⟩ := local_of_lsi G u ha hC h hdeg hs hu
  refine ⟨?_,hk⟩
  intro f
  rw [E_gradient]
  exact hl f
end
end Transition.Local

namespace Transition
open P8Hardcore Local

/-- R2, Lemma 9.1 (df:local). The last clause uses the very same constants
for every induced graph, including the remaining vertices after any feasible
pinning and the deletion of all forced sites. -/
theorem lemma91 (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DegreeLE G d → SingleCycle G →
      ∀ u : V → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
        LocalBounds G u C γ ∧
        ∀ (W : Type) [Fintype W] (e : W → V), Function.Injective e →
          LocalBounds (G.comap e) (u ∘ e) C γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := uniform_bounds hd ha ha'
  refine ⟨C,γ,hC,hγ,?_⟩
  intro V hV G hdeg hs u hu
  refine ⟨h _ G hdeg hs u hu,?_⟩
  intro W hW e he
  exact h _ _ (degree_comap G e he hdeg) (cycle_comap G e he hs)
    (u ∘ e) (fun i => hu (e i))
end Transition

#print axioms Transition.lemma91
