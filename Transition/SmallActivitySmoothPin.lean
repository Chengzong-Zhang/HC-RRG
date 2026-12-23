import Transition.SmallActivityGreenTensor
import Transition.SmallActivityGreenChain
import Transition.SmallActivityGreenFiber
import Transition.SmallActivityHerbstBound
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)

structure Reg (d : ℕ) (a K C θ : ℝ) : Prop where
  hd : 3 ≤ d
  ha : 0 < a
  hK : 0 < K
  hC : 0 < C
  hθ : 0 < θ
  hθ' : θ < 1
  cov : ∀ (T : Type) [Fintype T] (H : SimpleGraph T), Pseudoforest H → Good H d a K θ
  lsi : ∀ (T : Type) [Fintype T] (H : SimpleGraph T), Pseudoforest H →
    DegreeLE H d → ∀ v : T → ℝ, (∀ i, a ≤ v i ∧ v i ≤ 1.05) → ClassicalLSI H v C

theorem exists_reg (hd : 3 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ K C θ, Reg d a K C θ := by
  obtain ⟨K,θ,hK,hθ,hθ',hc⟩ := uniform_pseudo hd ha ha'
  obtain ⟨C,hC,hl⟩ := uniform_pseudo_lsi hd ha ha'
  exact ⟨K,C,θ,hd,ha,hK,hC,hθ,hθ',hc,hl⟩

def piR (B : Finset (Fin n)) := fiberK G (hardCore G u) B
def pseudo (B : Finset (Fin n)) := Pseudoforest (blockGraph G B)
variable {B R : Finset (Fin n)}

theorem sub_pseudo (h : pseudo G B) (hs : R ⊆ B) : pseudo G R :=
  pseudo_comap (blockGraph G B) h (fun j : ↥R => (⟨j.val,hs j.property⟩ : ↥B))
    (fun _ _ he => Subtype.ext (congrArg (fun z : ↥B => z.val) he))

theorem res_pseudo (h : pseudo G B) (X : State G) : Pseudoforest (Residual G B X) :=
  sub_pseudo G h (filter_subset _ _ : freeSet G B X ⊆ B)

theorem pi_cov (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (h : pseudo G B) (X : State G) :
    ∃ m, Certified G id m K θ ∧
    ∀ (a b : Fin n → ℝ) (f g : State G → ℝ), control G a f → control G b g →
      let μ := piR G u B X
      |mean μ (fun Y => f Y * g Y) - mean μ f * mean μ g| ≤ bil m a b := by
  let S := freeSet G B X
  have hp (i) := r.ha.trans_le (hu i).1
  obtain ⟨m,hm,hb⟩ := r.cov _ _ (res_pseudo G h X)
    (degree_comap G _ Subtype.val_injective hd) (fun i => u i.val) (fun i => hu i.val)
    (Fin n) G (fun i => i.val) (fun _ _ hij => hij)
  refine ⟨pad S m,pad_certified G id S hm,?_⟩
  intro a b f g h₁ h₂
  dsimp only [piR]
  rw [bil_pad,restore_mean G B X u hp,restore_mean G B X u hp,restore_mean G B X u hp]
  exact hb _ _ _ _ (control_pin G B X h₁) (control_pin G B X h₂)

theorem pi_lsi (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (h : pseudo G B) (X : State G) (f : State G → ℝ) :
    phiEnt (piR G u B X) (fun Y => (f Y)^2) ≤ C * mean (piR G u B X) (death G B f) := by
  have hp (i) := r.ha.trans_le (hu i).1
  unfold piR
  rw [restore_entropy G B X u f hp,restore_energy G B X u f hp]
  exact r.lsi _ _ (res_pseudo G h X) (degree_comap G _ Subtype.val_injective hd)
    (fun i => u i.val) (fun i => hu i.val) _

def Lip (B : Finset (Fin n)) (f : State G → ℝ) (L : ℝ) :=
  ∀ X, ∑ i ∈ B, changeSq G f X i ≤ L

theorem pin_lip {f : State G → ℝ} {L : ℝ} (h : Lip G B f L) (X : State G) :
    Lipschitz (Residual G B X) (f ∘ restore G B X) L := by
  intro Z
  let Y := restore G B X Z
  have he (i : ↥(freeSet G B X)) :
      changeSq (Residual G B X) (f ∘ restore G B X) Z i = changeSq G f Y i.val := by
    unfold changeSq deathAt birthGradient Y
    simp only [Function.comp_apply,restore_erase]
    by_cases hi : Available (Residual G B X) Z i
    · rw [dif_pos hi,dif_pos ((restore_available G B X Z i).mpr hi),restore_insert]
    rw [dif_neg hi,dif_neg (mt (restore_available G B X Z i).mp hi)]
  simp_rw [he]
  refine le_trans (le_of_eq (show (∑ i : ↥(freeSet G B X), changeSq G f Y i.val) = ∑ i ∈ freeSet G B X, changeSq G f Y i from sum_attach _ _)) ?_
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (h Y)

theorem pi_gauss (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (h : pseudo G B) (X : State G) (f : State G → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hf : Lip G B f L) :
    Centered (piR G u B X) (fun Y => f Y - mean (piR G u B X) f) (4*C*L) := by
  have hp (i) := r.ha.trans_le (hu i).1
  intro t
  unfold Z piR
  rw [restore_mean G B X u hp,restore_mean G B X u hp]
  exact subgauss (Residual G B X) (fun i => u i.val) (fun i => hp i.val)
    (fun i => (hu i.val).2) r.hC.le hL
    (r.lsi _ _ (res_pseudo G h X) (degree_comap G _ Subtype.val_injective hd)
      (fun i => u i.val) (fun i => hu i.val)) _ (pin_lip G hf X) t
end
end Transition.Smooth
#print axioms Transition.Smooth.pi_cov
#print axioms Transition.Smooth.pi_lsi
#print axioms Transition.Smooth.pi_gauss