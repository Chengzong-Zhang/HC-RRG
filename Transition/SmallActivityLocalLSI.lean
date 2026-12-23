import Transition.SmallActivityUnicycle
import Transition.SmallActivityLSI
import Transition.Inputs
namespace Transition.Local
open P8Hardcore Finset Real SimpleGraph
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

def ClassicalLSI (C : ℝ) : Prop :=
  ∀ f, phiEnt (hardCore G u) (fun X => (f X)^2) ≤ C * birthEnergy G u f

theorem scalar_lsi (hu : ∀ i, 0 < u i) {C : ℝ} (hc : 0 < C) (h : ClassicalLSI G u C) :
    Scalar G u (1/C) := by
  intro f
  obtain ⟨X,_,hmin⟩ := exists_min_image univ f ⟨emptyState G,mem_univ _⟩
  let g Y := f Y - f X
  let μ := hardCore G u
  have hμ : IsProbability μ := ⟨fun Y => (hardCore_pos G u hu Y).le,
    hardCore_sum G u fun i => (hu i).le⟩
  have hnon (Y) : 0 ≤ g Y := sub_nonneg.mpr (hmin Y (mem_univ Y))
  have he : (fun Y => √((g Y)^2)) = g := funext fun Y => Real.sqrt_sq (hnon Y)
  have hs := Small.entropy_variance hμ (f:=fun Y => g Y ^ 2) (fun _ => sq_nonneg _)
  rw [he] at hs
  have hb : birthEnergy G u g = birthEnergy G u f := by
    simp only [birthEnergy,g,sub_sub_sub_cancel_right]
  have hv : variance μ g = variance μ f := by
    have hmean : mean μ g = mean μ f - f X := by
      simp only [mean,g,mul_sub,sum_sub_distrib,← sum_mul,show ∑ Y, μ Y = 1 from hμ.2,one_mul]
    rw [variance,hmean]
    simp only [g,sub_sub_sub_cancel_right,variance]
  rw [← hv,← hb,one_div,inv_mul_le_iff₀ hc]
  exact hs.trans (h g)

def SingleCycle : Prop := G.IsAcyclic ∨ ∃ i j, (puncture G i j).IsAcyclic

def DegreeLE (d : ℕ) : Prop := ∀ i, (G.neighborSet i).ncard ≤ d

def UniformLSI (d : ℕ) (a C : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), DegreeLE H d → SingleCycle H →
  ∀ r : W → ℝ, (∀ i, a ≤ r i ∧ r i ≤ 1.05) → ClassicalLSI H r C

theorem degree_puncture {d : ℕ} (hd : DegreeLE G d) (i j : V) :
    DegreeLE (puncture G i j) d := by
  intro v
  have hsub : (puncture G i j).neighborSet v ⊆ G.neighborSet v := fun _ ha =>
    (deleteEdges_adj.mp ha).1
  exact (Set.ncard_le_ncard hsub).trans (hd v)

def fullConstant (C : ℝ) := min (1/C) (1/((1 + 2*1.05)/((1/C)/(1+1.05)) + 2))

theorem fullConstant_pos {C : ℝ} (hc : 0 < C) : 0 < fullConstant C := by
  unfold fullConstant
  positivity

theorem local_of_lsi {d : ℕ} {a C : ℝ} (ha : 0 < a) (hc : 0 < C)
    (hl : UniformLSI d a C) (hd : DegreeLE G d) (hs : SingleCycle G)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) :
    ClassicalLSI G u C ∧ ∀ g : Field G, Legal G g → fullConstant C * E G u g ≤ K G u g := by
  have hp (i) := ha.trans_le (hu i).1
  have hh := hl V G hd hs u hu
  have h := scalar_lsi G u hp hc hh
  refine ⟨hh,?_⟩
  intro g hg
  rcases hs with hf|⟨i,j,hf⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) ?_).trans
      (forest_coercive G u hp hf h g hg)
    rw [← mul_nonneg_iff_of_pos_left (partition_pos G u (fun i => (hp i).le)),← raw_E G u hp]
    exact sum_nonneg fun X _ => mul_nonneg (wpos G u hp X) (epos G u hp g X)
  · exact one_cycle_coercive G u i j hp (fun v => (hu v).2) hf (by positivity) h
      (scalar_lsi _ u hp hc (hl V _ (degree_puncture G hd i j) (.inl hf) u hu)) g hg

end
end Transition.Local
#print axioms Transition.Local.local_of_lsi
