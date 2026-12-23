import Transition.SmallActivityPrecision
import Transition.SmallActivityVariance
namespace Transition.Small
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 650000
attribute [local instance high] stateFintype

variable {n d : ℕ} (G : Graph n) {z : ℝ}

theorem bit_zero_one (i : Fin n) (X : State G) : bit G i X = 0 ∨ bit G i X = 1 := by
  unfold bit
  split <;> simp

theorem bit_nonneg (i : Fin n) (X : State G) : 0 ≤ bit G i X := by
  rcases bit_zero_one G i X with e|e <;> rw [e] <;> norm_num

theorem bit_marginal (hz : 0 < z) (i : Fin n) :
    z/(1+z) ≤ mean (law G z) (bit G i) + z/(1+z) *
      ∑ j, adjacencyEntry G i j * mean (law G z) (bit G j) := by
  let b := z/(1+z)
  let K := siteKernel G (fun _ => z) i
  let μ := law G z
  have hk : IsKernel K :=
    ⟨siteKernel_nonneg G _ (fun _ => hz) i,siteKernel_sum G _ (fun _ => hz) i⟩
  have hr : IsReversible μ K := siteKernel_balance G _ i
  have aux (X : State G) :
      b ≤ step K (bit G i) X + b * ∑ j, adjacencyEntry G i j * bit G j X := by
    rw [site_step_eq_common_coin G z hz]
    have he : bit G i (eraseState G X i) = 0 := by simp [bit,eraseState]
    rw [he,mul_zero,zero_add,← mul_add]
    apply le_mul_of_one_le_right (by unfold b; positivity)
    have ha (j) : 0 ≤ adjacencyEntry G i j * bit G j X := by
      apply mul_nonneg _ (bit_nonneg G j X)
      unfold adjacencyEntry
      split <;> norm_num
    by_cases ho : Available G (eraseState G X i) i
    · have h : bit G i (occupyIfAvailable G X i) = 1 :=
        if_pos ((occupyIfAvailable_mem G X i).mpr ho)
      rw [h]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => ha j)
    · rw [available_iff_neighbors] at ho
      have hi : i ∉ (eraseState G X i).val := by simp [eraseState]
      have hh : ¬ ∀ j ∈ (eraseState G X i).val, ¬ G.Adj i j := fun h => ho ⟨hi,h⟩
      push_neg at hh
      obtain ⟨j,hj,hij⟩ := hh
      have hm := (eraseState_mem_of_ne G X hij.ne.symm).mp hj
      have h : adjacencyEntry G i j * bit G j X = 1 := by simp [adjacencyEntry,hij,bit,hm]
      exact le_trans (h.ge.trans (single_le_sum (fun k _ => ha k) (mem_univ j)))
        (le_add_of_nonneg_left (bit_nonneg G i _))
  have hμ : ∑ X, μ X = 1 := hardCore_sum G _ (fun _ => hz.le)
  have h := sum_le_sum (s := univ) fun X _ => mul_le_mul_of_nonneg_left (aux X)
    (show 0 ≤ μ X from (hardCore_pos G _ (fun _ => hz) X).le)
  have hsum :
      (∑ X, μ X * (b * ∑ j, adjacencyEntry G i j * bit G j X)) =
      b * ∑ j, adjacencyEntry G i j * mean μ (bit G j) := by
    simp only [mean,mul_left_comm (μ _) b,← mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun X _ => by ring
  rw [← sum_mul,hμ,one_mul] at h
  simp only [mul_add,sum_add_distrib] at h
  rw [hsum] at h
  change b ≤ mean μ (step K (bit G i)) + _ at h
  rw [mean_step hk hr] at h
  exact h

theorem bit_variance_sum [Nonempty (Fin n)] (hz : 0 < z) (hz2 : z ≤ 2)
    (hd : ∀ i, degreeInto G univ i ≤ d) :
    (n:ℝ) * z ≤ 9 * (d+1:ℝ) * ∑ i, variance (law G z) (bit G i) := by
  let b := z/(1+z)
  let p := fun i => mean (law G z) (bit G i)
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b ≤ 2/3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hb3 : z ≤ 3*b := by
    have e : b*(1+z) = z := div_mul_cancel₀ _ (by positivity)
    nlinarith only [e,mul_le_mul_of_nonneg_left hz2 hb.le]
  have hp := (thermal G hz).1
  have hp0 (i) : 0 ≤ p i := (bit_mean_01 hp (bit_zero_one G i)).1
  have hv (i) : p i ≤ 3 * variance (law G z) (bit G i) := by
    rw [bit_var hp (bit_zero_one G i)]
    change p i ≤ 3 * (p i * (1 - p i))
    have hi : p i ≤ 2/3 := (bit_upper G hz i).trans hb2
    nlinarith only [mul_le_mul_of_nonneg_left hi (hp0 i)]
  have hsum : (∑ i, ∑ j, adjacencyEntry G i j * p j) ≤ d * ∑ j, p j := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (hp0 j)
    have hsymm (i) : adjacencyEntry G i j = adjacencyEntry G j i := by
      unfold adjacencyEntry
      rw [G.adj_comm]
    rw [sum_congr rfl (fun i _ => hsymm i),← degreeInto_eq_row_sum]
    exact_mod_cast hd j
  have hm := sum_le_sum (s := univ) fun i _ => bit_marginal G hz i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hm
  have hV := sum_le_sum (s := univ) fun i _ => hv i
  rw [← mul_sum] at hV
  have hs : 0 ≤ (d:ℝ) * ∑ i, p i :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hp0 i)
  have hw : (n:ℝ)*b ≤ (d+1:ℝ) * ∑ i, p i := by
    change (n:ℝ)*b ≤ (∑ i, p i) + b*(∑ i, ∑ j, adjacencyEntry G i j * p j) at hm
    nlinarith only [hm,mul_le_mul_of_nonneg_left hsum hb.le,
      mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) hs]
  nlinarith only [mul_le_mul_of_nonneg_left hb3 (Nat.cast_nonneg n : (0:ℝ) ≤ n),hw,
    mul_le_mul_of_nonneg_left hV (show (0:ℝ) ≤ d+1 by positivity)]

def overlap (z : ℝ) (X Y : State G) :=
  ∑ i, centered (law G z) (bit G i) X * bit G i Y

theorem overlap_lip [Nonempty (Fin n)] (hz : 0 < z) (X : State G) :
    unitLip G (overlap G z X) := by
  intro A B
  unfold overlap occupationHamming
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h := bit_mean_01 (thermal G hz).1 (bit_zero_one G i)
  have hc : |centered (law G z) (bit G i) X| ≤ 1 := by
    unfold centered
    apply abs_le.mpr
    rcases bit_zero_one G i X with e|e <;> rw [e] <;> constructor <;> linarith
  rw [← mul_sub,abs_mul]
  have he : |bit G i A - bit G i B| = occupationMismatch G A B i := by
    by_cases ha : i ∈ A.val <;> by_cases hb : i ∈ B.val <;>
      simp [bit,occupationMismatch,ha,hb]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans_eq he

theorem overlap_exists [Nonempty (Fin n)] (hz : 0 < z) (t : ℕ) :
    ∃ X : State G, survival n ^ t * (∑ i, variance (law G z) (bit G i)) ≤
      mean ((evolve (heatBath G z))^[t] (pointMass X)) (overlap G z X) -
        mean (law G z) (overlap G z X) := by
  let μ := law G z
  let P := heatBath G z
  let q X := (evolve P)^[t] (pointMass X)
  let Y i := centered μ (bit G i)
  let D X := mean (q X) (overlap G z X) - mean μ (overlap G z X)
  obtain ⟨hp,hk,_,_⟩ := thermal G hz
  have eq (X) : D X = ∑ i, Y i X * (step P)^[t] (Y i) X := by
    have hq : ∑ Z, q X Z = 1 := (time_prob hk t X).2
    have he (i) : (step P)^[t] (Y i) X = mean (q X) (bit G i) - mean μ (bit G i) := by
      rw [← point_duality]
      change (∑ Z, q X Z * (bit G i Z - mean μ (bit G i))) = _
      rw [show (∑ Z, q X Z * (bit G i Z - mean μ (bit G i))) =
        (∑ Z, q X Z * bit G i Z) - (∑ Z, q X Z) * mean μ (bit G i) by
          simp only [mul_sub,sum_sub_distrib,← sum_mul], hq,one_mul]
      rfl
    have ho (p : State G → ℝ) : mean p (overlap G z X) =
        ∑ i, Y i X * mean p (bit G i) := by
      simp only [mean,overlap,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun Z _ => mul_left_comm _ _ _
    simp only [D,ho,he,mul_sub,sum_sub_distrib]
  have he : mean μ D = ∑ i, corr μ P (Y i) t := by
    simp only [mean,eq,mul_sum,corr]
    rw [sum_comm]
  obtain ⟨X,_,hmax⟩ := exists_max_image univ D ⟨emptyState G,mem_univ _⟩
  refine ⟨X,?_⟩
  rw [mul_sum]
  refine (sum_le_sum (s := univ) fun i _ => bit_corr G hz i t).trans (he.ge.trans ?_)
  have h := sum_le_sum (s := univ) fun Z _ => mul_le_mul_of_nonneg_left
    (hmax Z (mem_univ _)) (hp.1 Z)
  rw [← sum_mul,hp.2,one_mul] at h
  exact h

end
end Transition.Small
