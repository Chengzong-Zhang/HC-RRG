import Transition.TableAvg
import Transition.SmallActivitySemantic91
import Transition.SmallActivityBridgeGap
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 450000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}


variable {γ : ℝ}
open Local

def UniformPanel (T : SimpleGraph V) (l γ : ℝ) :=
  ∀ A : Finset V, ∀ F : Slice T A → ℝ,
    γ * variance (hardCore (panel T A) (fun _ => l)) F ≤
      birthEnergy (panel T A) (fun _ => l) F

theorem scalar_any {W : Type} [Fintype W] (G : SimpleGraph W) (hl : 0 < l) (hγ : 0 < γ)
    (inst : Fintype (State G))
    (h : ∀ g, Legal G g → γ * E G (fun _ => l) g ≤ K G (fun _ => l) g) :
    ∀ f, γ * @variance _ inst (hardCore G (fun _ => l)) f ≤ birthEnergy G (fun _ => l) f := by
  rw [show inst = canonicalStates G from Subsingleton.elim _ _]
  exact Bridge.scalar_of_K G _ (fun _ => hl) hγ h

theorem birth_suffices {W : Type} [Fintype W] (G : SimpleGraph W) (hl : 0 < l)
    (inst : Fintype (State G)) (f g : State G → ℝ)
    (h : ∀ X : State G, (∑ v, if hv : Available G X v then
       l * (f (insertState G X v hv) - f X)^2 else 0) ≤ g X) :
    birthEnergy G (fun _ => l) f ≤ @mean _ inst (hardCore G (fun _ => l)) g := by
  rw [show inst = canonicalStates G from Subsingleton.elim _ _]
  unfold birthEnergy mean
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X)
    (hardCore_pos G (fun _ => l) (fun _ => hl) X).le

theorem panel_gap (hT : T.IsTree) (hd : 3 ≤ d)
    (hreg : ∀ v, (T.neighborSet v).ncard = d)
    (hl : 0 < l) (hl' : l ≤ 1.05) : ∃ γ : ℝ, 0 < γ ∧ UniformPanel T l γ := by
  obtain ⟨C,γ,_,hγ,h⟩ := lemma91_proved d hd (min l 1) (by positivity) (min_le_right _ _)
  refine ⟨γ,hγ,fun A => scalar_any (panel T A) hl hγ inferInstance ?_⟩
  have hdeg : DegreeLE (panel T A) d := by
    intro i
    have hf := Set.finite_of_ncard_ne_zero (show (T.neighborSet i.val).ncard ≠ 0 from
      by rw [hreg]; omega)
    exact (Set.ncard_le_ncard_of_injOn (fun j : ↑A => j.val) (fun _ h => h)
      Subtype.val_injective.injOn hf).trans_eq (hreg i.val)
  have hcycle : SingleCycle (panel T A) := cycle_comap T _ Subtype.val_injective (Or.inl hT.2)
  exact (h _ (panel T A) hdeg hcycle _ (fun _ => ⟨min_le_left _ _, hl'⟩)).1.2

theorem chart_budget (hx : Perfect N x) (hN : TreePorts T N) (hA : A ⊆ J)
    (ha : x ∈ frame N J A) (hl : 0 < l) (o : V) :
    birthEnergy (panel T A) (fun _ => l) (fun X => mark o (chart J X x)) ≤
      localMean T l J A (fun z => l * changeSum N o J z) x := by
  unfold localMean
  refine birth_suffices (panel T A) hl inferInstance _ _ ?_
  intro X
  let z := chart J X x
  have h₁ := hx.chart_piece hN ha hA X
  have h₂ : Perfect N z := hx.moves (put_moves ((points_sub X).trans hA) x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hA (f:=fun j => changeCost N o j z)
      (fun _ _ _ => change_nn _ _ _ _)) hl.le)
  rw [← sum_attach A,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : Available (panel T A) X i
  · have h₃ := h₂.piece_free hN h₁ hi
    have h₄ : freeIndicator N i.val z = 1 := (free_eq _ _ _).mpr h₃
    rw [dif_pos hi,hx.chart_insert hN ha hA hi,changeCost,h₄,one_mul]
    exact le_rfl
  rw [dif_neg hi]
  exact mul_nonneg hl.le (change_nn _ _ _ _)

theorem chart_residual (hx : Perfect N x) (hN : TreePorts T N) (hA : A ⊆ J)
    (ha : x ∈ frame N J A) (hl : 0 < l) (hγ : UniformPanel T l γ) (o : V) :
    localMean T l J A (fun z => γ*(mark o z-orbitAvg T N l J o z)^2 -
      l*changeSum N o J z) x ≤ 0 := by
  have hh := (hγ A (fun X => mark o (chart J X x))).trans (chart_budget hx hN hA ha hl o)
  have h₁ (X : Slice T A) : orbitAvg T N l J o (chart J X x) = localMean T l J A (mark o) x :=
    (hx.avg_fixed T l o (put_moves ((points_sub X).trans hA) x)).trans (avg_eq _ _ _ ha)
  simp only [localMean,variance,mean] at hh
  simp only [localMean,h₁,mean,mul_sub,sum_sub_distrib,sub_nonpos]
  rw [mul_sum] at hh
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
end
end Transition.Table

#print axioms Transition.Table.chart_residual
#print axioms Transition.Table.panel_gap
