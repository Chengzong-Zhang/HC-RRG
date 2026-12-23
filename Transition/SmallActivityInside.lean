import Transition.SmallActivityAction
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)
    (u : Fin n → ℝ) (g : Field G)

def qInside (Y : State G) := ∑ i ∈ B, u i * (g i Y)^2
def kInside (Y : State G) := ∑ i ∈ B, ∑ j ∈ B, polar G u g g Y i j

theorem polar_vanish (hg : Legal G g) (Y : State G) (i j : Fin n)
    (h : ¬Available G Y i ∨ ¬Available G Y j) :
    polar G u g g Y i j = 0 := by
  by_cases e : i = j
  · subst j
    simp [polar,hg i Y (h.elim id id)]
  by_cases a : G.Adj i j
  · rcases h with h|h <;> simp [polar,e,a,hg _ _ h]
  by_cases hj : Available G Y j
  · have hi := h.resolve_right (not_not.mpr hj)
    have hi' : ¬ Available G (insertState G Y j hj) i :=
      fun h' => hi ((available_insert_iff G Y j i hj).mp h').2.2
    simp [polar,e,a,birthGradient,hj,hg i _ hi,hg i _ hi']
  · simp [polar,e,a,birthGradient,hj]

theorem pin_qInside (hg : Legal G g) (Z : State (Residual G B X)) :
    qInside G B u g (restore G B X Z) =
      ∑ i : ↥(freeSet G B X), u i.val * (pinField G B X g i Z)^2 := by
  have hsub : freeSet G B X ⊆ B := filter_subset _ _
  unfold qInside
  rw [← sum_subset hsub (fun i hi h => by
    rw [hg _ _ (mt (restore_free G B X Z hi) h)]; simp)]
  rw [← sum_attach]
  rfl

theorem pin_kInside (hg : Legal G g) (Z : State (Residual G B X)) :
    kInside G B u g (restore G B X Z) =
      ∑ i, ∑ j, polar (Residual G B X) (fun k => u k.val)
        (pinField G B X g) (pinField G B X g) Z i j := by
  have hsub : freeSet G B X ⊆ B := filter_subset _ _
  unfold kInside
  rw [← sum_subset hsub (fun i hi h => sum_eq_zero (fun j _ =>
    polar_vanish G u g hg _ _ _ (.inl (mt (restore_free G B X Z hi) h))))]
  rw [← sum_attach]
  apply sum_congr rfl
  intro i _
  rw [← sum_subset hsub (fun j hj h =>
    polar_vanish G u g hg _ _ _ (.inr (mt (restore_free G B X Z hj) h)))]
  rw [← sum_attach]
  exact sum_congr rfl fun j _ => (pin_polar G B X u g Z i j).symm

theorem mean_qInside (hu : ∀ i, 0 < u i) (hg : Legal G g) :
    mean (fiberK G (hardCore G u) B X) (qInside G B u g) =
      E (Residual G B X) (fun i => u i.val) (pinField G B X g) := by
  rw [restore_mean G B X u hu]
  simp only [E,mean,Function.comp_apply,pin_qInside G B X u g hg,mul_sum]
  rw [sum_comm]

theorem mean_kInside (hu : ∀ i, 0 < u i) (hg : Legal G g) :
    mean (fiberK G (hardCore G u) B X) (kInside G B u g) =
      K (Residual G B X) (fun i => u i.val) (pinField G B X g) := by
  rw [restore_mean G B X u hu]
  simp only [K,fieldSum,mean,Function.comp_apply,pin_kInside G B X u g hg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
end
end Transition.Local
#print axioms Transition.Local.mean_kInside
