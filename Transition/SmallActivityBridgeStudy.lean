import Transition.SmallActivityBridgeSite
import Transition.SmallActivityBridgeBlend
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν : Measure (Record V)} {C : ℝ} {y : ℕ → ℝ} {l : ℝ}

def study (N : V → Fin d → V) (l : ℝ) (f : Record V → ℝ) : ℕ → V → Record V → ℝ
  | 0, i => site N i l f
  | k+1, i => fun t => blend (site N i l f t) (fun j => study N l f k (N i j) t)

theorem continuous_site {f : Record V → ℝ} (hf : Continuous f) :
    Continuous (site N o l f) :=
  hf.add (chance_continuous.mul ((hf.comp (shift_continuous o)).sub hf))

theorem continuous_study {f : Record V → ℝ} (hf : Continuous f) (k) (i) :
    Continuous (study N l f k i) := by
  induction k generalizing i with
  | zero => exact continuous_site hf
  | succ k ih =>
    simp only [study,blend,smul_eq_mul]
    exact continuous_const.mul ((continuous_site hf).add
      (continuous_finset_sum _ fun j _ => ih _))

section
variable {m : ℕ} (G : Graph m) (g : Field G) (R : State G → ℝ) (l : ℝ)
    {π : V → Fin m} (Y : State G → ℝ)

def graphSite (i : Fin m) (X : State G) :=
  Y X + ((if i ∈ X.val then 1 else 0)+l*(if Available G X i then 1 else 0))/(1+l) *
    (Y (toggle G X i) - Y X)

def graphStudy (d : ℕ) : ℕ → Fin m → State G → ℝ
  | 0, i => graphSite G l Y i
  | k+1, i => fun X => ((d:ℝ)+1)⁻¹ * (graphSite G l Y i X +
      rateAdj G (fun j => graphStudy d k j X) i)

theorem site_record (hπ : Covers N G π) {f : Record V → ℝ}
    (h : ∀ X, f (record G g R π X) = Y X) (i : V) (X : State G) :
    site N i l f (record G g R π X) = graphSite G l Y (π i) X := by
  rw [site,h,shift_record,h,chance,freeIndicator,legal_record G hπ]
  have hh : flag i (record G g R π X) = if π i ∈ X.val then 1 else 0 := by
    simp [flag,record,run]
  rw [hh]
  rfl

theorem study_record (hπ : Covers N G π) {f : Record V → ℝ}
    (h : ∀ X, f (record G g R π X) = Y X) (k : ℕ) (i : V) (X : State G) :
    study N l f k i (record G g R π X) = graphStudy G l Y d k (π i) X := by
  induction k generalizing i with
  | zero => exact site_record G g R l Y hπ h i X
  | succ k ih =>
    simp only [study,graphStudy,blend,site_record G g R l Y hπ h]
    rw [← hπ.sum i (fun j => graphStudy G l Y d k j X)]
    simp only [ih,smul_eq_mul]
end

theorem ScalarTest.study {F : V → Record V → ℝ} (h : ScalarTest N F) (l : ℝ) (k) :
    ScalarTest N (fun i => Table.study N l (F i) k i) := by
  refine ⟨fun i => continuous_study (h.1 i) _ _,?_⟩
  intro m G g R W _ π hπ
  obtain ⟨Y,hY⟩ := h.2 G g R π hπ
  refine ⟨fun X i => graphStudy G l (fun X => Y X i) d k i X,?_⟩
  intro s i
  exact study_record G g R l (fun X => Y X (π s.2 i)) (hπ s.2)
    (fun X => hY (X,s.2) i) k i s.1
end
end Transition.Table
#print axioms Transition.Table.ScalarTest.study