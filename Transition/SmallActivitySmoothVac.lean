import Transition.SmallActivityTransfer
import Transition.SmallActivityVacant
import Transition.SmallActivityAdjCost
namespace Transition.Smooth
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)

def Uses (B : Finset (Fin n)) (F : State G → ℝ) :=
  ∀ X Y, (∀ i ∈ B, i ∈ X.val ↔ i ∈ Y.val) → F X = F Y

theorem vac_uses (S : Finset (Fin n)) : Uses G S (vacant G S) := by
  intro X Y h
  have he : Disjoint X.val S ↔ Disjoint Y.val S := by
    rw [disjoint_left,disjoint_left]
    exact ⟨fun hh i hi hs => hh ((h i hs).mpr hi) hs,fun hh i hi hs => hh ((h i hs).mp hi) hs⟩
  by_cases hx : Disjoint X.val S
  · simp only [vacant,if_pos hx,if_pos (he.mp hx)]
  simp only [vacant,if_neg hx,if_neg (mt he.mpr hx)]

variable {B S R : Finset (Fin n)} {F : State G → ℝ}
theorem uses_mono (hf : Uses G S F) (h : S ⊆ B) : Uses G B F :=
  fun X Y hh => hf X Y (fun i hi => hh i (h hi))

theorem uses_mean (hu : ∀ i, 0 < u i) (hf : Uses G B F) (X : State G) :
    mean (fiberK G (hardCore G u) B X) F = mean (hardCore G (restricted G B X u)) F := by
  refine mean_restricted G B X u hu F F (fun Y _ => hf _ _ (fun i hi => ?_))
  simp [freePart,hi]

theorem vac_floor (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (hs : S ⊆ B) (X : State G) :
    1 ≤ 3^S.card * mean (fiberK G (hardCore G u) B X) (vacant G S) := by
  let v := restricted G B X u
  have hp : ∀ i, 0 ≤ v i := restricted_nonneg G B X u (fun i => (hu i).le)
  have hq (i) : v i ≤ 2 := by
    unfold v restricted
    split
    · linarith [hu' i]
    norm_num
  rw [uses_mean G u hu (uses_mono G (vac_uses G S) hs),Amp.mean_idx]
  have hv := vacancy_bound G v hp hq S
  rw [raw_normal G v hp,mul_left_comm] at hv
  exact le_of_mul_le_mul_left (by rw [mul_one];exact hv) (partition_pos G v hp)

theorem vac_eq (v w : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i = if i ∈ S then 0 else v i) (F : State G → ℝ) :
    mean (hardCore G v) (fun Y => vacant G S Y * F Y) =
      mean (hardCore G v) (vacant G S) * mean (hardCore G w) F := by
  have he (X : State G) : weight G v X * vacant G S X = weight G w X := by
    by_cases hx : Disjoint X.val S
    · rw [vacant,if_pos hx,mul_one]
      exact prod_congr rfl fun i hi => by rw [h i,if_neg (disjoint_left.mp hx hi)]
    obtain ⟨i,hi,hs⟩ := not_disjoint_iff.mp hx
    rw [vacant,if_neg hx,mul_zero]
    exact (prod_eq_zero hi ((h i).trans (if_pos hs))).symm
  have hs : mean (hardCore G v) (vacant G S) = partition G w / partition G v := by
    simp only [mean,hardCore,div_mul_eq_mul_div,he,← sum_div,partition_fin]
  rw [hs]
  simp only [mean,hardCore,div_mul_eq_mul_div,← mul_assoc,he,← sum_div]
  field_simp [(partition_pos G w hw).ne',(partition_pos G v hv).ne']

theorem pi_change (hu : ∀ i, 0 < u i) (hs : S ⊆ B) (hr : R ⊆ B)
    (X Y : State G) (h : freeSet G R Y = freeSet G B X \ S)
    (hf : Uses G R F) :
    let μ := fiberK G (hardCore G u) B X
    mean μ (fun Z => vacant G S Z * F Z) =
      mean μ (vacant G S) * mean (fiberK G (hardCore G u) R Y) F := by
  dsimp only
  have h1 := uses_mono G (vac_uses G S) hs
  have h2 := uses_mono G hf hr
  have h3 : Uses G B (fun Z => vacant G S Z * F Z) :=
    fun Z W hh => congrArg₂ (· * ·) (h1 Z W hh) (h2 Z W hh)
  rw [uses_mean G u hu h3,uses_mean G u hu h1,uses_mean G u hu hf]
  apply vac_eq G _ _ (restricted_nonneg G B X u (fun i => (hu i).le))
    (restricted_nonneg G R Y u (fun i => (hu i).le))
  intro i
  by_cases hi : i ∈ S <;> simp [restricted,h,hi]
end
end Transition.Smooth
#print axioms Transition.Smooth.pi_change
#print axioms Transition.Smooth.vac_floor