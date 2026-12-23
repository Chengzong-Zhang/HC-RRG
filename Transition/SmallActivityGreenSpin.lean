import Transition.SmallActivityGreenSlice
import Transition.SmallActivityGreenJoin
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (c : Fin n)

def covAt (μ f g : State G → ℝ) :=
  mean μ (fun X => f X*g X) - mean μ f * mean μ g

def Dominates (μ : State G → ℝ) (m : Fin n → Fin n → ℝ) :=
  ∀ (a b : Fin n → ℝ) (f g : State G → ℝ), control G a f → control G b g →
    |covAt G μ f g| ≤ bil m a b

theorem cov_split (hu : ∀ i, 0 < u i) (f g : State G → ℝ) :
    covAt G (hardCore G u) f g =
      weightZero G u c * covAt G (absent G u c) f g +
      weightOne G u c * covAt G (present G u c) f g +
      weightZero G u c * weightOne G u c *
       ((mean (present G u c) f - mean (absent G u c) f) *
        (mean (present G u c) g - mean (absent G u c) g)) := by
  have he : weightZero G u c = 1 - weightOne G u c :=
    eq_sub_of_add_eq (masses G u c hu).2.2
  unfold covAt
  simp only [split_mean G u c hu,he]
  ring

theorem control_vacancy : control G (fun j => if G.Adj c j then 1 else 0) (vacancyAt G c) := by
  intro j X
  dsimp only
  by_cases hj : Available G X j
  · rw [birthGradient,dif_pos hj,vacancyAt,vacancyAt]
    have he : (∀ i ∈ (insertState G X j hj).val, ¬ G.Adj c i) ↔
        ¬ G.Adj c j ∧ (∀ i ∈ X.val, ¬ G.Adj c i) := by
      simp only [Local.inserted_mem]
      exact ⟨fun h => ⟨h j (Or.inl rfl),fun i hi => h i (Or.inr hi)⟩,
        fun ⟨h1,h2⟩ i hi => hi.elim (fun hei => hei.symm ▸ h1) (h2 i)⟩
    by_cases ha : G.Adj c j
    · rw [if_pos ha,if_neg (fun h => (he.mp h).1 ha)]
      split <;> norm_num
    simp [he,ha]
  rw [birthGradient,dif_neg hj]
  split <;> norm_num

theorem vacancy_identity (hu : ∀ i, 0 < u i) :
    weightOne G u c =
      u c * (weightZero G u c * mean (absent G u c) (vacancyAt G c)) := by
  have hh := slice_db G u c hu (fun _ => 1)
  have hm : mean (present G u c) (fun _ => 1) = 1 := by
    simp only [mean,mul_one]
    exact (fiber_kernel G _ _ (hardCore_pos G u hu)).2 _
  rw [hm,mul_one,weighted_absent G u c hu] at hh
  rw [weighted_absent G u c hu,hh]
  apply congrArg (u c * ·)
  refine sum_congr rfl fun X _ => ?_
  by_cases hx : c ∈ X.val
  · simp [hx]
  by_cases hv : ∀ j ∈ X.val, ¬ G.Adj c j
  · have ha := (available_iff_neighbors G X c).mpr ⟨hx,hv⟩
    simp [hx,vacancyAt,hv,inserted,ha]
  simp [hx,vacancyAt,hv]

theorem change_identity (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    weightOne G u c * (mean (present G u c) f - mean (absent G u c) f) =
      (u c * weightZero G u c) * (covAt G (absent G u c) f (vacancyAt G c) +
      mean (absent G u c) (fun X => vacancyAt G c X * (inserted G c f X-f X))) := by
  rw [mul_sub,slice_db G u c hu,vacancy_identity G u c hu,covAt]
  have h (X) : vacancyAt G c X * inserted G c f X =
      f X * vacancyAt G c X + vacancyAt G c X * (inserted G c f X-f X) := by ring
  simp only [mean,h,mul_add,sum_add_distrib]
  ring

theorem change_error (hu : ∀ i, 0 < u i) {f : State G → ℝ} {a : Fin n → ℝ}
    (hf : control G a f) :
    |mean (absent G u c) (fun X => vacancyAt G c X * (inserted G c f X - f X))| ≤ a c := by
  have hp : IsProbability (absent G u c) :=
    ⟨(fiber_kernel G _ _ (hardCore_pos G u hu)).1 _,(fiber_kernel G _ _ (hardCore_pos G u hu)).2 _⟩
  have ha : 0 ≤ a c := (abs_nonneg _).trans (hf c (emptyState G))
  unfold mean
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ X, absent G u c X * a c)
    (sum_le_sum fun X _ => ?_) (by rw [← sum_mul,hp.2,one_mul]))
  dsimp only
  by_cases hx : c ∈ X.val
  · have hh : absent G u c X = 0 := by simp [absent,fiberK,empty_absent,hx]
    simp [hh]
  rw [abs_mul,abs_of_nonneg (hp.1 X)]
  apply mul_le_mul_of_nonneg_left _ (hp.1 X)
  by_cases hv : ∀ j ∈ X.val, ¬ G.Adj c j
  · have hi := (available_iff_neighbors G X c).mpr ⟨hx,hv⟩
    rw [vacancyAt,if_pos hv,one_mul,inserted,dif_pos hi]
    simpa only [birthGradient,dif_pos hi] using hf c X
  simpa [vacancyAt,hv] using ha

theorem change_bound {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    {m : Fin n → Fin n → ℝ} (hm : Dominates G (absent G u c) m)
    {f : State G → ℝ} {a : Fin n → ℝ} (hf : control G a f) :
    |mean (present G u c) f - mean (absent G u c) f| ≤
      3^(d+1) * ∑ i, a i * responseVector G m c i := by
  have he : ∑ i, a i * responseVector G m c i =
      bil m a (fun j => if G.Adj c j then 1 else 0) + a c := by
    simp only [responseVector,mul_add,sum_add_distrib,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq',if_pos (mem_univ _),add_comm]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases hj : G.Adj c j <;> simp [hj]
  rw [he]
  obtain ⟨h0,h1,hh⟩ := masses G u c hu
  have hp := floor G u c hd hu hu'
  have hc := hm _ _ _ _ hf (control_vacancy G c)
  have hb := (abs_add_le _ _).trans (add_le_add hc (change_error G u c hu hf))
  have hn := (abs_nonneg _).trans hb
  have hq := mul_le_mul_of_nonneg_left hb (mul_pos (hu c) h0).le
  rw [← abs_of_pos (mul_pos (hu c) h0),← abs_mul,← change_identity G u c hu,
    abs_mul,abs_of_pos h1,abs_of_pos (mul_pos (hu c) h0)] at hq
  apply le_of_mul_le_mul_left _ h1
  refine hq.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (hu c).le (by linarith only [hh,h1])).trans
      ((div_le_iff₀ (by positivity : (0:ℝ) < 3^(d+1))).mp hp)) hn |>.trans_eq (by ring))
end
end Transition.Green
#print axioms Transition.Green.change_bound