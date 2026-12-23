import Transition.SmallActivitySplit
import Transition.SmallActivityPeel
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}
variable (G : Graph n) (W : Finset (Fin n))

def totalDeg := ∑ i ∈ W, (deg G W i : ℝ)
def sparse (η : ℝ) := ∀ U ⊆ W, totalDeg G U ≤ 2 * (1+η) * U.card
def tag (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else 0

theorem tag_nonneg (S : Finset (Fin n)) (i : Fin n) : 0 ≤ tag S i := by
  unfold tag; split <;> norm_num

theorem tag_sum {S : Finset (Fin n)} (h : S ⊆ W) : ∑ i ∈ W, tag S i = (S.card:ℝ) := by
  rw [← sum_subset h]
  · simp [tag]
  exact fun i _ hi => if_neg hi

theorem high_bound {η : ℝ} (h : sparse G W η) :
    ((high G W).card:ℝ) ≤ 2 * η * W.card + 2 * (thin G W).card := by
  have hv (i) (hi : i ∈ W) : 2 + tag (high G W) i ≤ (deg G W i:ℝ) + 2 * tag (thin G W) i := by
    simp only [tag,high,thin,mem_filter,hi,true_and]
    split_ifs <;> norm_cast <;> omega
  have hs := sum_le_sum hv
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    tag_sum W (show high G W ⊆ W from filter_subset _ _),
    tag_sum W (show thin G W ⊆ W from filter_subset _ _)] at hs
  have ht := h W Subset.rfl
  unfold totalDeg at ht
  linarith

theorem transpose (f : Fin n → ℝ) :
    (∑ i ∈ W, ∑ j ∈ N G W i, f j) = ∑ i ∈ W, ∑ _j ∈ N G W i, f i := by
  simp only [N,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.adj_comm j i]

def cost (k : ℕ) (i j : Fin n) :=
  tag (high G W) i + tag (high G W) j + tag (low G W) i * (2 / ((k:ℝ)+1))

theorem base_edge {i j : Fin n} (hi : i ∈ W) (hj : j ∈ N G W i) (k : ℕ) :
    (∑ π : Rank n, if base G W k π i ≠ base G W k π j then (1:ℝ) else 0) ≤
      cost G W k i j * Fintype.card (Rank n) := by
  obtain ⟨hj',ha⟩ := mem_filter.mp hj
  have hlo := tag_nonneg (low G W) i
  have hhi := tag_nonneg (high G W) i
  have hhj := tag_nonneg (high G W) j
  have hbound : (∑ π : Rank n, if base G W k π i ≠ base G W k π j then (1:ℝ) else 0)
      ≤ (1:ℝ) * Fintype.card (Rank n) :=
    (sum_le_sum (g:= fun _ => (1:ℝ)) (fun _ _ => by split <;> norm_num)).trans_eq (by simp)
  by_cases h : i ∈ low G W ∧ j ∈ low G W
  · have hr := (R_mem G W j i).mpr ⟨h.2,h.1,ha.symm⟩
    refine (split_bound _ (R_deg G W) (R_symm G W) hr k).trans
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [cost,show tag (low G W) i = 1 from if_pos h.1,one_mul]
    exact le_add_of_nonneg_left (add_nonneg hhi hhj)
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  unfold cost
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases h1 : i ∈ low G W
  · have h2 : j ∈ high G W := mem_filter.mpr ⟨hj',lt_of_not_ge
      (fun hl => h ⟨h1,mem_filter.mpr ⟨hj',hl⟩⟩)⟩
    rw [show tag (high G W) j = 1 from if_pos h2]
    exact le_add_of_nonneg_left hhi
  have h2 : i ∈ high G W := mem_filter.mpr ⟨hi,lt_of_not_ge
    (fun hl => h1 (mem_filter.mpr ⟨hi,hl⟩))⟩
  rw [show tag (high G W) i = 1 from if_pos h2]
  exact le_add_of_nonneg_right hhj

theorem all_cost {d : ℕ} (hd : Local.DegreeLE G d) (k : ℕ) :
    (∑ i ∈ W, ∑ j ∈ N G W i, cost G W k i j) ≤
      2 * (d:ℝ) * (high G W).card + 4 / ((k:ℝ)+1) * W.card := by
  simp only [cost,sum_add_distrib]
  rw [transpose G W]
  have hh : (∑ i ∈ W, ∑ _j ∈ N G W i, tag (high G W) i) ≤ d * ((high G W).card:ℝ) := by
    rw [← tag_sum W (show high G W ⊆ W from filter_subset _ _),mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (deg_bound G W hd i)) (tag_nonneg _ _)
  refine add_le_add (show _ ≤ 2 * (d:ℝ) * (high G W).card by linarith) ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_const,nsmul_eq_mul]
  by_cases hi : i ∈ low G W
  · rw [show tag (low G W) i = 1 from if_pos hi,one_mul]
    exact (mul_le_mul_of_nonneg_right (show ((N G W i).card:ℝ) ≤ 2 by
      exact_mod_cast (show (N G W i).card ≤ 2 from (mem_filter.mp hi).2))
      (by positivity : (0:ℝ) ≤ 2/((k:ℝ)+1))).trans_eq (by ring)
  rw [show tag (low G W) i = 0 from if_neg hi,zero_mul,mul_zero]
  positivity

theorem core_cost {d : ℕ} (hd : Local.DegreeLE G d) (k : ℕ) {η : ℝ} (h : sparse G W η) :
    (∑ π : Rank n, cut G W (base G W k π)) ≤
      (4 * (d:ℝ) * (thin G W).card + (4*d*η + 4 / ((k:ℝ)+1)) * W.card) *
        Fintype.card (Rank n) := by
  unfold cut
  rw [sum_comm]
  refine le_trans (b := (∑ i ∈ W, ∑ j ∈ N G W i, cost G W k i j) *
    Fintype.card (Rank n)) ?_ ?_
  · rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm,sum_mul]
    exact sum_le_sum fun j hj => base_edge G W hi hj k
  refine mul_le_mul_of_nonneg_right ((all_cost G W hd k).trans ?_) (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (high_bound G W h) (Nat.cast_nonneg (α:=ℝ) d)]

theorem peeled_card : ((thin G W).card:ℝ) + (peel G W).card = W.card := by
  rw [← tag_sum W (show thin G W ⊆ W from filter_subset _ _),
    ← tag_sum W (show peel G W ⊆ W from filter_subset _ _),← sum_add_distrib]
  refine (sum_congr rfl (g:= fun _ => (1:ℝ)) (fun i hi => ?_)).trans (by simp)
  by_cases h : 1 < deg G W i
  · simp [tag,peel,thin,hi,h,not_le.mpr h]
  simp [tag,peel,thin,hi,h,le_of_not_gt h]

theorem range_cost {d : ℕ} (hd : Local.DegreeLE G d) (k t : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (h : sparse G W η) :
    (∑ s ∈ range t, ∑ π : Rank n, cut G W (labels G k π s W)) ≤
      (4 * (d:ℝ) + t * (4*d*η + 4 / ((k:ℝ)+1))) * W.card *
        Fintype.card (Rank n) := by
  induction t generalizing W with
  | zero =>
    rw [sum_range_zero]
    positivity
  | succ t ih =>
    have hsub : peel G W ⊆ W := filter_subset _ _
    have hh := ih (peel G W) (fun U hu => h U (hu.trans hsub))
    have hm : (t:ℝ) * (4*d*η + 4 / ((k:ℝ)+1)) * (peel G W).card *
        Fintype.card (Rank n) ≤
        (t:ℝ) * (4*d*η + 4 / ((k:ℝ)+1)) * W.card * Fintype.card (Rank n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)) (Nat.cast_nonneg _)
    rw [sum_range_succ']
    simp only [cut_peel,Nat.cast_add,Nat.cast_one]
    refine (add_le_add hh (core_cost G W hd k h)).trans ?_
    rw [← peeled_card G W] at hm ⊢
    linarith
end
end Transition.Part
#print axioms Transition.Part.range_cost
