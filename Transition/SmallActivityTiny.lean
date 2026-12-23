import Transition.SmallActivityCoupon
namespace Transition.Small
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 450000
attribute [local instance high] stateFintype
variable {n d : ℕ} (G : Graph n) {z : ℝ}

theorem insert_card {V : Type} (H : SimpleGraph V) (X : State H) (i : V)
    (hi : Available H X i) : (insertState H X i hi).val.card = X.val.card + 1 :=
  card_insert_of_not_mem hi.1

theorem exists_dense_state (hd : ∀ i, degreeInto G univ i ≤ d) :
    ∃ X : State G, (n:ℝ) ≤ (d + 1:ℝ) * count X.val := by
  obtain ⟨X,_,hmax⟩ := exists_max_image (univ : Finset (State G))
    (fun Y => Y.val.card) ⟨emptyState G,mem_univ _⟩
  let C (i : Fin n) := insert i (univ.filter (G.Adj i))
  have cover : univ ⊆ X.val.biUnion C := by
    intro i _
    by_cases hi : i ∈ X.val
    · exact mem_biUnion.mpr ⟨i,hi,mem_insert_self _ _⟩
    by_contra h
    have ha : Available G X i := (available_iff_neighbors G X i).mpr
      ⟨hi,fun j hj e => h (mem_biUnion.mpr ⟨j,hj,mem_insert_of_mem
        (mem_filter.mpr ⟨mem_univ _,e.symm⟩)⟩)⟩
    have bad := hmax (insertState G X i ha) (mem_univ _)
    rw [insert_card] at bad
    omega
  have hc : n ≤ (d + 1) * X.val.card := by
    calc
      n = (univ : Finset (Fin n)).card := by simp
      _ ≤ _ := card_le_card cover
      _ ≤ ∑ i ∈ X.val, (C i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ X.val, (d + 1) := sum_le_sum fun i _ =>
        (card_insert_le _ _).trans (Nat.add_le_add_right (hd i) _)
      _ = _ := by simp [mul_comm]
  refine ⟨X,?_⟩
  unfold count
  exact_mod_cast hc

theorem bit_upper (hz : 0 < z) (i : Fin n) :
    mean (law G z) (bit G i) ≤ z / (1+z) := by
  let K := siteKernel G (fun _ => z) i
  have hk : IsKernel K :=
    ⟨siteKernel_nonneg G _ (fun _ => hz) i,siteKernel_sum G _ (fun _ => hz) i⟩
  have hr : IsReversible (law G z) K := siteKernel_balance G _ i
  rw [← mean_step hk hr]
  calc
    _ ≤ ∑ X, law G z X * (z/(1+z)) := by
      refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (hardCore_pos G _ (fun _ => hz) X).le
      rw [site_step_eq_common_coin G z hz]
      have he : bit G i (eraseState G X i) = 0 := by simp [bit,eraseState]
      rw [he,mul_zero,zero_add]
      apply mul_le_of_le_one_right (by positivity)
      unfold bit
      split <;> norm_num
    _ = _ := by rw [← sum_mul,hardCore_sum G _ (fun _ => hz.le),one_mul]

theorem count_sum (X : State G) : count X.val = ∑ i, bit G i X := by
  simp [count,bit,← sum_filter]

theorem stationary_count (hz : 0 < z) :
    mean (law G z) (fun X => count X.val) ≤ n * z := by
  unfold mean
  simp only [count_sum G,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, z := sum_le_sum fun i _ =>
      (bit_upper G hz i).trans (div_le_self hz.le (by linarith))
    _ = _ := by simp

theorem time_prob {S : Type} [Fintype S] {P : S → S → ℝ} (hk : IsKernel P)
    (t : ℕ) (x : S) : IsProbability ((evolve P)^[t] (pointMass x)) := by
  induction t with
  | zero => exact probability_pointMass x
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact evolve_probability hk ih

/-- A finite quantitative separation estimate. The denominator is the actual
expected number of unvisited particles of the initial independent set. -/
theorem coupon_tv [Nonempty (Fin n)] (hn : 2 ≤ n) (hz : 0 < z) (t : ℕ)
    (X : State G) (m : ℝ) (hm : 0 < m) (he : draw^[t] count X.val = m) :
    1 - (4 + 2*n*z) / m ≤ distAt G z t X := by
  obtain ⟨hp,hk,_,_⟩ := thermal G hz
  let test (Y : State G) : ℝ := if m/2 ≤ count Y.val then 1 else 0
  have htest (Y) : test Y = 0 ∨ test Y = 1 := by unfold test; split <;> simp
  have htv := obs_tv hp (time_prob hk t X) htest
  rw [point_duality] at htv
  have hvar := missed_variance hn t X.val
  rw [he] at hvar
  have hlo : 1 - 4 / m ≤ (step (heatBath G z))^[t] test X := by
    refine le_trans ?_ ((draw_minorant (by omega) t X.val m hm).trans
      (missed_dominated G hz t X.val X (Subset.refl _) (m/2)))
    rw [sub_le_sub_iff_left]
    exact (mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 4 / m^2)).trans_eq
      (by field_simp; ring)
  have hhi : mean (law G z) test ≤ 2*n*z/m := by
    apply (le_div_iff₀ hm).mpr
    calc
      _ ≤ 2 * mean (law G z) (fun Y => count Y.val) := by
        unfold mean
        rw [sum_mul,mul_sum]
        refine sum_le_sum fun Y _ => ?_
        rw [mul_assoc,mul_left_comm (2:ℝ)]
        apply mul_le_mul_of_nonneg_left _ (hp.1 Y)
        have h0 : 0 ≤ count Y.val := by unfold count; positivity
        unfold test
        split <;> linarith
      _ ≤ _ := by linarith [stationary_count G hz]
  rw [dist_bridge]
  refine le_trans ?_ htv
  rw [add_div]
  linarith only [hlo,hhi]

end
end Transition.Small
