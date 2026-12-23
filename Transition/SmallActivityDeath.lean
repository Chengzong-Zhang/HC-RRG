import Transition.SmallActivityBlock
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)

def deathAt {V : Type} (H : SimpleGraph V) (f : State H → ℝ) (i : V) (Y : State H) :=
  (f Y - f (eraseState H Y i))^2

def death (f : State G → ℝ) (Y : State G) := ∑ i ∈ B, deathAt G f i Y

theorem erase_val (i : Fin n) :
    (eraseState G X i).val = X.val.erase i :=
  congrArg (fun h => @Finset.erase (Fin n) h X.val i)
    (Subsingleton.elim _ _)

theorem death_nonneg (f : State G → ℝ) (Y) : 0 ≤ death G B f Y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem fiber_pos (μ : State G → ℝ) (hμ : ∀ Y, 0 < μ Y) (Y : State G) :
    0 < fiberK G μ B X Y ↔ Y ∈ extFiber G B X := by
  by_cases hy : Y ∈ extFiber G B X
  · have h := (hμ Y).trans_le (single_le_sum (f:=μ) (fun Z _ => (hμ Z).le) hy)
    rw [fiberK,if_pos hy]
    exact iff_of_true (div_pos (hμ Y) h) hy
  · simp [fiberK,hy]

theorem fiber_path (μ : State G → ℝ) (hμ : ∀ Y, 0 < μ Y) {δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ Y, 0 < fiberK G μ B X Y → δ ≤ fiberK G μ B X Y)
    (f : State G → ℝ) :
    variance (fiberK G μ B X) f ≤ B.card / δ * mean (fiberK G μ B X) (death G B f) := by
  let ν := fiberK G μ B X
  let F := fixedPart G B X
  let D Y := ν Y * death G B f Y
  let S (k : ℕ) := univ.filter (fun Y => (freePart G B Y).val.card ≤ k)
  have hk := fiber_kernel G μ B hμ
  have hp : IsProbability ν := ⟨hk.1 X,hk.2 X⟩
  have hd (Y) : 0 ≤ D Y := mul_nonneg (hp.1 Y) (death_nonneg G B f Y)
  have hz (Y) (hy : Y ∈ extFiber G B X) (h : (freePart G B Y).val.card = 0) :
      Y = F := by
    have e := fixed_union G B X hy
    rw [card_eq_zero.mp h,union_empty] at e
    exact Subtype.ext e.symm
  have h (t : ℝ) (k : ℕ) (Y : State G) (hy : Y ∈ extFiber G B X)
      (he : (freePart G B Y).val.card = k) :
      2*δ*t*(f Y - f F) ≤ (∑ Z ∈ S k, D Z) + k*δ*t^2 := by
    induction k generalizing Y with
    | zero =>
      rw [hz Y hy he,sub_self,mul_zero,Nat.cast_zero,zero_mul,zero_mul,add_zero]
      exact sum_nonneg fun Z _ => hd Z
    | succ k ih =>
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (freePart G B Y).val.card by rw [he]; omega)
      have hib := (mem_inter.mp hi).2
      let Z := eraseState G Y i
      have hZ : Z ∈ extFiber G B X := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [← (mem_filter.mp hy).2,show Z.val = Y.val.erase i from erase_val G Y i]
        ext j
        by_cases hj : j = i
        · simp [hj,hib]
        · simp [hj]
      have hZ' : (freePart G B Z).val.card = k := by
        have e : (freePart G B Z).val = (freePart G B Y).val.erase i := by
          change Z.val ∩ B = (Y.val ∩ B).erase i
          rw [show Z.val = Y.val.erase i from erase_val G Y i]
          ext j
          simp only [mem_erase,mem_inter,and_assoc]
        rw [e,card_erase_of_mem hi,he,Nat.add_sub_cancel]
      have hedge : δ * (f Y - f Z)^2 ≤ D Y :=
        mul_le_mul (hb Y ((fiber_pos G B X μ hμ Y).mpr hy))
          (single_le_sum (f:=fun j => deathAt G f j Y) (fun j _ => sq_nonneg _) hib)
          (sq_nonneg _) (hp.1 Y)
      have hsub : insert Y (S k) ⊆ S (k+1) := by
        intro W hw
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases mem_insert.mp hw with rfl|hw
        · exact he.le
        · exact Nat.le_succ_of_le (mem_filter.mp hw).2
      have hs := sum_le_sum_of_subset_of_nonneg (f:=D) hsub (fun W _ _ => hd W)
      rw [sum_insert (by simp [S,he])] at hs
      push_cast
      nlinarith only [hs,ih Z hZ hZ',hedge,mul_nonneg hδ.le (sq_nonneg (f Y - f Z - t))]
  let E := mean ν (death G B f)
  have hE : 0 ≤ E := sum_nonneg fun Y _ => hd Y
  refine (Small.variance_compare hp f (f F)).trans ?_
  have hs (Y) : ν Y * (f Y - f F)^2 ≤ ν Y * (B.card / δ * E) := by
    rcases (hp.1 Y).eq_or_lt with hY|hY
    · rw [← hY,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ hY.le
    have hy := (fiber_pos G B X μ hμ Y).mp hY
    by_cases he : (freePart G B Y).val.card = 0
    · rw [hz Y hy he,sub_self,zero_pow (by decide : 2 ≠ 0)]
      positivity
    let k := ((freePart G B Y).val.card:ℝ)
    have hk' : 0 < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (show k ≤ (B.card:ℝ) from
        Nat.cast_le.mpr (card_le_card inter_subset_right)) hδ.le) hE)
    let t := (f Y - f F)/k
    have hh : 2*δ*t*(f Y-f F) ≤ E + k*δ*t^2 := (h t _ Y hy rfl).trans
      (add_le_add (sum_le_sum_of_subset_of_nonneg (f:=D) (filter_subset _ _) (fun W _ _ => hd W)) le_rfl)
    have hi := mul_le_mul_of_nonneg_left hh hk'.le
    rw [mul_add k,show k * (2*δ*t*(f Y-f F)) = 2*δ*(f Y-f F)^2 by unfold t; field_simp; ring,
      show k*(k*δ*t^2) = δ*(f Y-f F)^2 by unfold t; field_simp; ring] at hi
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith only [hi]
  have hm := sum_le_sum (s:=univ) fun Y _ => hs Y
  rw [← sum_mul,hp.2,one_mul] at hm
  exact hm
end
end Transition.Local
#print axioms Transition.Local.fiber_path
