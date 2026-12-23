import Transition.SmallActivityGreenPad
import Transition.SmallActivityAction
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (c : Fin n)
open scoped Sym2
variable {W : Type} (A : SimpleGraph W) (e : Fin n → W)

theorem control_pin (B : Finset (Fin n)) (X : State G)
    {a : Fin n → ℝ} {f : State G → ℝ} (hf : control G a f) :
    control (Residual G B X) (fun i => a i.val) (f ∘ restore G B X) := by
  intro i Y
  have hh := hf i.val (restore G B X Y)
  by_cases hi : Available (Residual G B X) Y i
  · rw [birthGradient,dif_pos ((restore_available G B X Y i).mpr hi)] at hh
    rw [birthGradient,dif_pos hi,Function.comp_apply,restore_insert]
    exact hh
  rw [birthGradient,dif_neg hi,abs_zero]
  exact (abs_nonneg _).trans hh

theorem forest_pin {d : ℕ} (hd : DegreeLE G d)
    (he : ∀ i j, G.Adj i j → A.Adj (e i) (e j))
    (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    {C γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) (hsmall : η*(2*d) ≤ γ/2)
    (B : Finset (Fin n)) (X : State G)
    (hf : (Residual G B X).IsAcyclic)
    (h : LocalBounds (Residual G B X) (fun i => u i.val) C γ) :
    ∃ m, Certified A e m (8/γ) ((1+η)⁻¹) ∧
    ∀ (a b : Fin n → ℝ) (f g : State G → ℝ), control G a f → control G b g →
      let μ := fiberK G (hardCore G u) B X
      |mean μ (fun Y => f Y * g Y) - mean μ f * mean μ g| ≤ bil m a b := by
  let S := freeSet G B X
  let r : ↥S → Fin n := fun i => i.val
  have hi : Function.Injective r := Subtype.val_injective
  obtain ⟨m,hp,hs,hb,hr⟩ := forest_covariance (Residual G B X) (fun i => u i.val) A
    (fun i => e i.val) (degree_comap G r hi hd) (fun i => hu i.val) (fun i => hu' i.val)
    hf hγ h hη hsmall (fun i j hij => he i.val j.val hij)
  refine ⟨pad S m,pad_certified A e S ⟨hp,hs,hr⟩,?_⟩
  intro a b f g h₁ h₂
  dsimp only
  rw [bil_pad,restore_mean G B X u hu,restore_mean G B X u hu,restore_mean G B X u hu]
  exact hb _ _ _ _ (control_pin G B X h₁) (control_pin G B X h₂)

theorem forest_except {v : Fin n} (hf : (G.deleteEdges {s(c,v)}).IsAcyclic)
    (X : State G) : (Residual G (univ.erase c) X).IsAcyclic := by
  let S := freeSet G (univ.erase c) X
  have hx (i : ↥S) : i.val ≠ c := (mem_erase.mp (mem_filter.mp i.property).1).1
  refine acyclic_inj _ _ (fun i : ↥S => i.val) Subtype.val_injective hf ?_
  intro i j h
  refine SimpleGraph.deleteEdges_adj.mpr ⟨h,?_⟩
  simp only [Set.mem_singleton_iff,Sym2.eq_iff]
  rintro (⟨h₁,_⟩|⟨_,h₂⟩)
  · exact hx i h₁
  exact hx j h₂
end
end Transition.Green
#print axioms Transition.Green.forest_pin
#print axioms Transition.Green.forest_except