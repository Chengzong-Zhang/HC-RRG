import Transition.SmallActivityInside
import Transition.SmallActivityTailBound
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {n d : ℕ} (G : Graph n) (B : Finset (Fin n))

def Frozen (w : State G → ℝ) := ∀ X Y : State G, Y.val \ B = X.val \ B → w Y = w X

theorem frozen_expect (μ : State G → ℝ) (hμ : ∀ X, 0 < μ X)
    {w : State G → ℝ} (hw : Frozen G B w) (f : State G → ℝ) :
    mean μ (fun X => w X * f X) =
      mean μ (fun X => w X * mean (fiberK G μ B X) f) := by
  rw [← mean_step (fiber_kernel G μ B hμ) (fiber_reversible G μ B) (fun X => w X * f X)]
  apply sum_congr rfl
  intro X _
  apply congrArg (μ X * ·)
  change mean (fiberK G μ B X) (fun Y => w Y * f Y) = w X * mean (fiberK G μ B X) f
  simp only [mean]
  rw [mul_sum]
  apply sum_congr rfl
  intro Y _
  by_cases h : Y ∈ extFiber G B X
  · rw [hw X Y (mem_filter.mp h).2,mul_left_comm]
  · simp [fiberK,h]

def UniformInside (d : ℕ) (a γ : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), DegreeLE H d → SingleCycle H →
  ∀ v : V → ℝ, (∀ i, a ≤ v i ∧ v i ≤ 1.05) →
  ∀ h : Field H, Legal H h → γ * E H v h ≤ K H v h

theorem one_selected {a γ : ℝ} (ha : 0 < a) (hh : UniformInside d a γ)
    (hG : DegreeLE G d) (u : Fin n → ℝ) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    {g : Field G} (hg : Legal G g) {w : State G → ℝ} (hw : Frozen G B w)
    (hp : ∀ X, 0 ≤ w X)
    (hs : ∀ X, 0 < w X → SingleCycle (G.comap (fun i : ↥B => i.val))) :
    γ * mean (hardCore G u) (fun X => w X * qInside G B u g X) ≤
      mean (hardCore G u) (fun X => w X * kInside G B u g X) := by
  have hv (i) := ha.trans_le (hu i).1
  have hμ (X) := hardCore_pos G u hv X
  rw [frozen_expect G B _ hμ hw (qInside G B u g),frozen_expect G B _ hμ hw (kInside G B u g)]
  rw [mean,mean,mul_sum]
  apply sum_le_sum
  intro X _
  rw [mul_left_comm γ,mul_left_comm γ]
  rcases (hp X).eq_or_lt with hz|hz
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ (hμ X).le
  apply mul_le_mul_of_nonneg_left _ hz.le
  rw [mean_qInside G B X u g hv hg,mean_kInside G B X u g hv hg]
  exact hh _ _ (degree_comap G _ Subtype.val_injective hG) (residual_cycle G B X (hs X hz))
    (fun i => u i.val) (fun i => hu i.val) _ (legal_pin G B X hg)

theorem marked_energy (u : Fin n → ℝ) (g : Field G) (w : Finset (Fin n) → State G → ℝ)
    (W : State G → Finset (Fin n))
    (hw : ∀ X i, (∑ B : Finset (Fin n), if i ∈ B then w B X else 0) =
      if i ∈ W X then 1 else 0) (X : State G) :
    (∑ B, w B X * qInside G B u g X) = ∑ i ∈ W X, u i * (g i X)^2 := by
  have he (B) :
      w B X * qInside G B u g X =
      ∑ i, (if i ∈ B then w B X else 0) * (u i * (g i X)^2) := by
    simp only [qInside,ite_mul,zero_mul,← sum_filter,filter_univ_mem,mul_sum]
  simp only [he]
  rw [sum_comm]
  simp only [← sum_mul,hw]
  simp only [ite_mul,zero_mul,one_mul,← sum_filter,filter_univ_mem]

/-- Section 11, inside-block inequality. The weights include deterministic
partitions (zero or one) and averages over independent partition seeds. -/
theorem inside_bound (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ m : ℕ, ∀ J : Graph m, DegreeLE J d →
      ∀ u : Fin m → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
      ∀ g : Field J, Legal J g → ∀ W : State J → Finset (Fin m),
      ∀ w : Finset (Fin m) → State J → ℝ,
      (∀ B, Frozen J B (w B)) → (∀ B X, 0 ≤ w B X) →
      (∀ B X, 0 < w B X → SingleCycle (J.comap (fun i : ↥B => i.val))) →
      (∀ X i, (∑ B : Finset (Fin m), if i ∈ B then w B X else 0) =
        if i ∈ W X then 1 else 0) →
      γ * mean (hardCore J u) (fun X => ∑ i ∈ W X, u i * (g i X)^2) ≤
      mean (hardCore J u) (fun X => ∑ B, w B X * kInside J B u g X) := by
  obtain ⟨_,γ,_,hγ,h⟩ := uniform_bounds hd ha ha'
  have hin : UniformInside d a γ := by
    intro V hV H hH hs v hv
    exact (h V H hH hs v hv).2
  refine ⟨γ,hγ,?_⟩
  intro m J hJ u hu g hg W w hw hp hs hc
  have hsum := sum_le_sum (s:=univ) fun B _ =>
    one_selected J B ha hin hJ u hu hg (hw B) (hp B) (hs B)
  rw [← mul_sum] at hsum
  have flip (r : Finset (Fin m) → State J → ℝ) :
      (∑ B, mean (hardCore J u) (fun X => w B X * r B X)) =
      mean (hardCore J u) (fun X => ∑ B, w B X * r B X) := by
    simp only [mean,mul_sum]
    rw [sum_comm]
  rw [flip (fun B => qInside J B u g),flip (fun B => kInside J B u g)] at hsum
  simpa only [marked_energy J u g w W hc] using hsum

end
end Transition.Local
#print axioms Transition.Local.inside_bound
