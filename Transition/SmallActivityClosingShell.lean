import Transition.SmallActivityTruncCharge
import Transition.SmallActivityMarkPicone
namespace Transition.Closing
open P8Hardcore Finset Real Local Part Smooth Relative
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {n d : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) 

def localD (r : ℕ) := ∑ i, D G u (ball G r i) (weightedField G u g i)
def remoteD (r : ℕ) := ∑ i, D G u (ball G r i)ᶜ (weightedField G u g i)
def layerD (r L : ℕ) := ∑ i, D G u (Smooth.rim G (ball G r i) L) (weightedField G u g i)

theorem local_charge (r : ℕ) (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hg : Legal G g) :
    localD G u g r ≤ Trunc.Ht G u g r + 1.05*((d:ℝ)+1)*E G u g :=
  Trunc.charge G u g r hd hu hu' hg

theorem remote_eq (k : ℕ) (hk : 1 ≤ k) (hu : ∀ i, 0 < u i) :
    remoteD G u g k = H G u g - Trunc.Ht G u g k := by
  rw [eq_sub_iff_add_eq,Trunc.Ht_ball]
  have he : H G u g =
      ∑ i, ∑ j, mean (hardCore G u) (diffTerm G u g i j) := by
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    exact (Amp.mean_idx G u _).symm
  rw [he,remoteD,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm,← sum_add_sum_compl (ball G k i)]
  refine congrArg (_ + ·) (show D G u (ball G k i)ᶜ (weightedField G u g i) = _ from ?_)
  refine sum_congr rfl fun j hj => ?_
  have hn : ¬ Close G k i j := fun h => (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : i ≠ j := by rintro rfl;exact hn close_refl
  have ha : ¬ G.Adj i j := fun h => hn ((close_adj h).mono hk)
  rw [Trunc.site_birth G u hu]
  refine sum_congr rfl fun X _ => ?_
  rw [diffTerm,if_pos ⟨he,ha⟩]
  by_cases h : Available G X j
  · simp only [birthGradient,dif_pos h,weightedField,← mul_sub,mul_pow,sq_sqrt (hu i).le]
    ring
  simp [birthGradient,h]

theorem ball_sub {r s : ℕ} (hr : r ≤ s) (i : Fin n) : ball G r i ⊆ ball G s i :=
  fun _ hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.mono hr⟩

theorem local_mono (hu : ∀ i, 0 < u i) {r s : ℕ} (hr : r ≤ s) :
    localD G u g r ≤ localD G u g s :=
  sum_le_sum fun i _ => D_mono G u hu _ (ball_sub G hr i)

theorem remote_mono (hu : ∀ i, 0 < u i) {r s : ℕ} (hr : r ≤ s) :
    remoteD G u g s ≤ remoteD G u g r :=
  sum_le_sum fun i _ => D_mono G u hu _ (compl_subset_compl.mpr (ball_sub G hr i))

theorem layer_disjoint (i : Fin n) (s L : ℕ) :
    Smooth.rim G (ball G (s+(L+2)) i) L ⊆
      ball G (s+2*(L+2)) i \ ball G s i := by
  intro y hy
  obtain ⟨j,hj,x,hx,h⟩ := (mem_filter.mp hy).2
  have ha := (mem_filter.mp hx).2
  have hj' := mem_compl.mp (mem_filter.mp hj).1
  have h1 : Close G (L+1) y j := h.elim (fun hh => hh.mono (by omega)) (fun hh =>
    hh.trans (close_adj ha.symm))
  have h2 : Close G (L+1) y x := h.elim (fun hh => hh.trans (close_adj ha))
    (fun hh => hh.mono (by omega))
  have hc := (mem_filter.mp (mem_filter.mp hx).1).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hc.trans h2.symm).mono (by omega)⟩,
    fun hm => hj' (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hm).2.trans h1).mono (by omega)⟩)⟩

theorem layer_le (hu : ∀ i, 0 < u i) (s L : ℕ) :
    layerD G u g (s+(L+2)) L + localD G u g s ≤ localD G u g (s+2*(L+2)) := by
  rw [layerD,localD,localD,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (add_le_add (D_mono G u hu _ (layer_disjoint G i s L)) le_rfl).trans_eq
    (sum_sdiff (ball_sub G (show s ≤ s+2*(L+2) by omega) i))

theorem thin_layer (hu : ∀ i, 0 < u i) (k L N : ℕ) {ε : ℝ}
    (hh : localD G u g (k+N*(2*(L+2))) < (N:ℝ)*ε) :
    ∃ r, k ≤ r ∧ r ≤ k+N*(2*(L+2)) ∧ layerD G u g r L ≤ ε := by
  by_contra! hn
  have h (l : ℕ) (hl : l ≤ N) : (l:ℝ)*ε ≤ localD G u g (k+l*(2*(L+2))) := by
    induction l with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact sum_nonneg fun _ _ => sum_nonneg fun i _ => siteCost_nonneg G u _ hu i
    | succ l ih =>
      let s := k+l*(2*(L+2))
      have ht : k+(l+1)*(2*(L+2)) = s+2*(L+2) := by unfold s;ring
      have hs : s+2*(L+2) ≤ k+N*(2*(L+2)) := ht.ge.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
      have hp := hn (s+(L+2)) (by unfold s;omega) (by omega)
      rw [ht,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (add_le_add hp.le (ih (by omega))).trans (layer_le G u g hu s L)
  exact not_le_of_gt hh (h N le_rfl)
end
end Transition.Closing
#print axioms Transition.Closing.remote_eq
#print axioms Transition.Closing.thin_layer