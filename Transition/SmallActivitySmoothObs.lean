import Transition.SmallActivitySmoothWalk
import Transition.SmallActivitySmoothVac
import Transition.SmallActivitySmoothPin
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B R J : Finset (Fin n)} {i : Fin n} {X Y : State G}

theorem insert_flip (hi : Available G X i) : Flip G i X (insertState G X i hi) := by
  intro j hj
  rw [inserted_mem,or_iff_right hj]

theorem erase_flip : Flip G i X (eraseState G X i) := by
  intro j hj
  simp [erase_val,hj]

theorem change_flip (f : State G → ℝ) {t : ℝ} (h : ∀ Y, Flip G i X Y → |f Y - f X| ≤ t) :
    changeSq G f X i ≤ t^2 := by
  unfold changeSq deathAt birthGradient
  by_cases hi : Available G X i
  · rw [dif_pos hi,eraseState_of_absent G i X hi.1,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,
      ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h _ (insert_flip G hi)) _
  rw [dif_neg hi,zero_pow (by decide : 2 ≠ 0),add_zero,sub_sq_comm,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _ (erase_flip G)) _

theorem flip_control (f : State G → ℝ) (v : Fin n → ℝ)
    (h : ∀ i X Y, Flip G i X Y → |f Y-f X| ≤ v i) : control G v f := by
  intro i X
  unfold birthGradient
  split
  · exact h i X _ (insert_flip G ‹_›)
  simpa using h i X X (fun _ _ => Iff.rfl)

theorem vac_flip (S : Finset (Fin n)) (h : Flip G i X Y) :
    |vacant G S Y - vacant G S X| ≤ if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    unfold vacant
    split <;> split <;> norm_num
  have he := vac_uses G S X Y (fun j hj => h j (fun e => hi (e ▸ hj)))
  rw [if_neg hi,he,sub_self,abs_zero]

def sites (B J : Finset (Fin n)) := J.biUnion (Part.N G B)
def obs (B J : Finset (Fin n)) (b : Fin n → ℝ) (X : State G) :=
  ∑ j ∈ J, b j * vacant G (Part.N G B j) X
def inc (B J : Finset (Fin n)) (b : Fin n → ℝ) (x : Fin n) :=
  ∑ j ∈ J, if x ∈ Part.N G B j then |b j| else 0
def normSq (J : Finset (Fin n)) (b : Fin n → ℝ) := ∑ j ∈ J, b j ^ 2

theorem inc_pos (B J : Finset (Fin n)) (b : Fin n → ℝ) (x : Fin n) : 0 ≤ inc G B J b x :=
  sum_nonneg fun _ _ => by split <;> simp

theorem obs_uses (B J : Finset (Fin n)) (b : Fin n → ℝ) :
    Uses G (sites G B J) (obs G B J b) :=
  fun X Y h => sum_congr rfl fun j hj => congrArg (b j * ·) (vac_uses G _ X Y
    (fun k hk => h k (mem_biUnion.mpr ⟨j,hj,hk⟩)))

theorem obs_flip (B J : Finset (Fin n)) (b : Fin n → ℝ) (h : Flip G i X Y) :
    |obs G B J b Y - obs G B J b X| ≤ inc G B J b i := by
  rw [obs,obs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (vac_flip G (Part.N G B j) h) (abs_nonneg (b j))).trans_eq
    (by split <;> simp)

theorem inc_sq (hd : DegreeLE G d) (B J : Finset (Fin n)) (b : Fin n → ℝ) :
    (∑ i, inc G B J b i ^ 2) ≤ ((d:ℝ)+1)^2 * normSq J b := by
  let v (j) := if j ∈ J then |b j| else 0
  have hv (j) : 0 ≤ v j := by unfold v;split <;> simp
  have he : (∑ i, v i ^ 2) = normSq J b := by
    simp only [v,ite_pow,zero_pow (by decide : 2 ≠ 0),sq_abs,← sum_filter,filter_univ_mem,normSq]
  have hh := ball_sq G hd 1 v
  rw [pow_one,he] at hh
  refine le_trans (sum_le_sum fun i _ => pow_le_pow_left₀ (inc_pos G B J b i) ?_ 2) hh
  rw [inc,← sum_filter]
  let S := J.filter (fun j => i ∈ Part.N G B j)
  have hs : S ⊆ ball G 1 i := fun j hj => mem_filter.mpr
    ⟨mem_univ _,close_adj (mem_filter.mp (mem_filter.mp hj).2).2.symm⟩
  exact le_trans (le_of_eq (sum_congr rfl fun j hj =>
    (show |b j| = v j from (if_pos (mem_filter.mp hj).1).symm)))
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hv j))

theorem obs_lip (hd : DegreeLE G d) (B R J : Finset (Fin n)) (b : Fin n → ℝ) :
    Lip G R (obs G B J b) (((d:ℝ)+1)^2 * normSq J b) := by
  intro X
  refine le_trans (sum_le_sum fun _ _ => change_flip G _ (fun Y h => obs_flip G B J b h)) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => sq_nonneg _)).trans
    (inc_sq G hd B J b)
end
end Transition.Smooth
#print axioms Transition.Smooth.obs_lip