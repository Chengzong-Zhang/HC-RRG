import Transition.RelaxedSlow
import Transition.SmallActivityBridge
namespace Transition.Relaxed
open P8Hardcore Finset Transition.ExitPath
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G)

theorem W_binomial (σ : Bool) (i : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    W G S σ i z ≤ (Fintype.card V).choose i * (z^i : ℝ) := by
  have hs : layers G S.val σ i ⊆ powersetCard i univ :=
    fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2.1⟩
  have hi : (1+z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc
    _ ≤ ∑ _ ∈ layers G S.val σ i, z ^ i := by
      refine sum_le_sum fun _ _ => mul_le_of_le_one_right (by positivity) ?_
      exact pow_le_one₀ (by positivity) hi
    _ ≤ ∑ _ ∈ powersetCard i (univ : Finset V), z ^ i :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = _ := by simp [card_powersetCard]

theorem mass_filter {A : Type} [Fintype A] (μ : A → ℝ) (E : A → Prop) [DecidablePred E] :
    mass μ E = ∑ x with E x, μ x := by
  rw [mass,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x <;> simp [h]

theorem basin_sum (j : ℕ) {z : ℝ} (hz : 0 < z) :
    mass (hardCore G (fun _ => z)) (fun Y => (Y.val \ S.val).card ≤ j) =
      (∑ i ∈ range (j+1), W G S true i z) * (1+z)^S.val.card /
        partition G (fun _ => z) := by
  let E := fun Y : State G => (Y.val \ S.val).card ≤ j
  have hmap (Y : State G) (hy : Y ∈ univ.filter E) :
      (Y.val \ S.val).card ∈ range (j+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hy).2)
  change mass _ E = _
  rw [mass_filter,← sum_fiberwise_of_maps_to hmap,sum_mul,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [W_layer G S true G (base_rule G S) i (by positivity : 0 < 1+z),
    div_mul_cancel₀ _ (by positivity),layerWeight,sum_div]
  refine sum_congr ?_ fun Y _ => rfl
  ext Y
  simp only [mem_filter,mem_univ,true_and,E]
  exact ⟨And.right,fun he => ⟨he.symm ▸ Nat.le_of_lt_succ (mem_range.mp hi),he⟩⟩

theorem basin_upper (j : ℕ) {z : ℝ} (hz : 0 < z) :
    mass (hardCore G (fun _ => z)) (fun Y => (Y.val \ S.val).card ≤ j) ≤
      (∑ i ∈ range (j+1), (Fintype.card V).choose i * (z^i : ℝ)) *
        (1+z)^S.val.card / partition G (fun _ => z) := by
  rw [basin_sum G S j hz]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => W_binomial G S true i hz.le)
      (by positivity)) (partition_pos _ _ fun _ => hz.le).le

theorem basin_tv [Nonempty V] {z : ℝ} (hz : 1 ≤ z) (X : State G) (hs : S.val ⊆ X.val)
    (j t : ℕ) (hj : X.val.card - S.val.card ≤ j) :
    1 - (∑ i ∈ range (j+1), (Fintype.card V).choose i * (z^i : ℝ)) *
      (1+z)^S.val.card / partition G (fun _ => z) - t * W G S false j z ≤
      totalVariation ((evolve (heatBath G z))^[t] (pointMass X)) (hardCore G (fun _ => z)) :=
  le_trans (sub_le_sub (sub_le_sub_left (basin_upper G S j (by linarith : 0 < z)) 1) (le_refl _))
    (maximum_tv G S X hz hs j t (by rwa [card_sdiff hs]))

theorem max_start {n : ℕ} [NeZero n] (G : Graph n) {d m j : ℕ} {z r c : ℝ} (hz : 1 ≤ z)
    (hm : ∃ U : State G, m ≤ U.val.card) (hu : ∀ U : State G, U.val.card ≤ m+j)
    (hw : ∀ S : State G, S.val.card = m →
      (∑ i ∈ range (j+1), n.choose i * (z^i : ℝ)) *
        (1+z)^m / partition G (fun _ => z) +
        (⌈Real.exp (r*N n d*L d)⌉₊ : ℝ) * W G S false j z ≤ Real.exp (-c*N n d*L d)) :
    MaxStart G d z r c := by
  intro X hx
  obtain ⟨U,hU⟩ := hm
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (hU.trans (hx U))
  let S : State G := ⟨T,X.property.mono fun _ h => ht h⟩
  have hs : S.val.card = m := he
  rw [Small.dist_bridge]
  have hh := basin_tv G S hz X ht j ⌈Real.exp (r*N n d*L d)⌉₊
    (by rw [hs]; have := hu X; omega)
  rw [Fintype.card_fin,hs] at hh
  refine le_trans ?_ hh
  linarith [hw S hs]
end
end Transition.Relaxed
