import Transition.RelaxedCut
import Transition.Strip

namespace Transition.Relaxed
open P8Hardcore Finset Real
noncomputable section
open Classical

theorem mass_bridge {A : Type} [Fintype A] (μ : A → ℝ) (E : A → Prop) :
    Transition.mass μ E = ExitPath.mass μ E := ExitPath.mean_flag μ E

variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G) {z : ℝ}

theorem jump_exterior (X Y : State G) :
    (Y.val \ S.val).card ≤
      (X.val \ S.val).card + ((X.val \ Y.val).card + (Y.val \ X.val).card) := by
  have hs : Y.val \ S.val ⊆ (X.val \ S.val) ∪ (Y.val \ X.val) := by
    intro i hi
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hi
    by_cases h : i ∈ X.val
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h,hn⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hy,h⟩))
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (Nat.le_add_left _ _) _)

theorem exterior_inner {j r : ℕ} {R : State G → State G → Prop}
    (hr : ∀ X Y, R X Y → (X.val \ Y.val).card + (Y.val \ X.val).card ≤ r)
    {X : State G} (hx : inner R (basin G S j) X) :
    (X.val \ S.val).card ∈ Icc (j+1-r) j := by
  obtain ⟨hx,Y,hy,hn⟩ := hx
  unfold basin at hx hn
  have h := (jump_exterior G S X Y).trans (Nat.add_le_add_left (hr X Y hy) _)
  exact mem_Icc.mpr ⟨by omega,hx⟩

theorem mass_layers {A : Type} [Fintype A] {μ : A → ℝ} (hp : IsProbability μ)
    (E : A → Prop) (k : A → ℕ) (J : Finset ℕ) (h : ∀ x, E x → k x ∈ J) :
    ExitPath.mass μ E ≤ ∑ i ∈ J, ExitPath.mass μ (fun x => k x = i) := by
  have hmap (x : A) (hx : x ∈ univ.filter E) : k x ∈ J := h x (mem_filter.mp hx).2
  rw [mass_filter,← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun i _ => ?_
  rw [mass_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
    (fun x _ _ => hp.1 x)

theorem inside_layer {i j : ℕ} (hij : i ≤ j) (hz : 0 < z) :
    W G S true i z * ((1+z)^S.val.card / partition G (fun _ => z)) ≤
      ExitPath.mass (hardCore G (fun _ => z)) (basin G S j) := by
  rw [← rim_eq G S hz i,mass_filter,mass_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro Y hy
    have h : (Y.val \ S.val).card = i := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,h.le.trans hij⟩
  · exact fun Y _ _ => (hardCore_pos _ _ (fun _ => hz) Y).le

theorem thin_of_layers (hz : 0 < z) (i j r : ℕ) (hij : i ≤ j) {T : ℝ}
    {R : State G → State G → Prop}
    (hr : ∀ X Y, R X Y → (X.val \ Y.val).card + (Y.val \ X.val).card ≤ r)
    (hsmall : ExitPath.mass (hardCore G (fun _ => z)) (basin G S j) ≤ 1/2)
    (hprofile : ∑ k ∈ Icc (j+1-r) j, W G S true k z ≤ exp (-T)/4 * W G S true i z) :
    ThinCut (hardCore G (fun _ => z)) R T := by
  refine ⟨basin G S j,?_,?_,?_⟩
  · rw [mass_bridge]
    exact basin_positive G S hz j
  · rwa [mass_bridge]
  · rw [mass_bridge,mass_bridge]
    have hp : IsProbability (hardCore G (fun _ => z)) :=
      ⟨fun x => (hardCore_pos _ _ (fun _ => hz) x).le,hardCore_sum _ _ (fun _ => hz.le)⟩
    refine le_trans (mass_layers hp _ (fun X => (X.val \ S.val).card) _
      (fun X hx => exterior_inner G S hr hx)) ?_
    let F := (1+z)^S.val.card / partition G (fun _ => z)
    have hF : 0 ≤ F := div_nonneg (by positivity) (partition_pos _ _ fun _ => hz.le).le
    calc
      _ = ∑ k ∈ Icc (j+1-r) j, W G S true k z * F :=
          sum_congr rfl fun k _ => rim_eq G S hz k
      _ ≤ exp (-T)/4 * W G S true i z * F := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hprofile hF
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (inside_layer G S hij hz) (by positivity)

theorem thin_bounded (hz : 0 < z) (i j : ℕ) (hij : i ≤ j) {T ρ : ℝ}
    (hsmall : ExitPath.mass (hardCore G (fun _ => z)) (basin G S j) ≤ 1/2)
    (hprofile : ∑ k ∈ Icc (j+1-⌊ρ⌋₊) j, W G S true k z ≤ exp (-T)/4 * W G S true i z) :
    ThinCut (hardCore G (fun _ => z)) (fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤ ρ) T :=
  thin_of_layers G S hz i j ⌊ρ⌋₊ hij (fun _ _ h => Nat.le_floor h) hsmall hprofile
end
end Transition.Relaxed
