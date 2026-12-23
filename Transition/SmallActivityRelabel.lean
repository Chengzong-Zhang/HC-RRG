import Transition.SmallActivityComap
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (e : W ≃ V) (u : V → ℝ)

omit [Fintype V] [Fintype W] in
theorem push_weight (X : State (G.comap e)) :
    weight (G.comap e) (u ∘ e) X = weight G u (pushState G e X) := by
  change (∏ i ∈ X.val, u (e i)) = ∏ i ∈ X.val.map e.toEmbedding, u i
  rw [prod_map]; rfl

theorem push_partition :
    partition (G.comap e) (u ∘ e) = partition G u :=
  Fintype.sum_equiv (relabel G e) _ _ (fun X => push_weight G e u X)

theorem push_mean (f : State G → ℝ) :
    mean (hardCore (G.comap e) (u ∘ e)) (f ∘ pushState G e) = mean (hardCore G u) f := by
  refine Fintype.sum_equiv (relabel G e) _ _ (fun X => ?_)
  simp only [hardCore,push_weight,push_partition,Function.comp_apply]
  rfl

theorem push_entropy (f : State G → ℝ) :
    phiEnt (hardCore (G.comap e) (u ∘ e)) (f ∘ pushState G e) = phiEnt (hardCore G u) f := by
  rw [phiEnt,phiEnt,push_mean]
  exact congrArg (· - mean (hardCore G u) f * Real.log (mean (hardCore G u) f))
    (push_mean G e u (fun X => f X * Real.log (f X)))

theorem push_energy (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    birthEnergy (G.comap e) (u ∘ e) (f ∘ pushState G e) = birthEnergy G u f := by
  rw [← death_eq G u hu,← death_eq (G.comap e) (u ∘ e) (fun i => hu (e i))]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  have he : deathAt (G.comap e) (f ∘ pushState G e) i = deathAt G f (e i) ∘ pushState G e := by
    funext X
    simp [deathAt,push_erase]
  rw [he,push_mean]

theorem push_lsi (hu : ∀ i, 0 < u i) {C : ℝ} (h : ClassicalLSI (G.comap e) (u ∘ e) C) :
    ClassicalLSI G u C := by
  intro f
  have hh := h (f ∘ pushState G e)
  rw [push_energy G e u hu] at hh
  exact (push_entropy G e u (fun X => (f X)^2)).symm.trans_le hh

end
end Transition.Local
#print axioms Transition.Local.push_lsi
