import Transition.SmallActivitySmoothBoundary

namespace HC_RRG
open Classical Finset Real P8Hardcore Transition Transition.Local Transition.Smooth
noncomputable section
set_option maxHeartbeats 900000

variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ)

def conditionalBirth (μ : State G → ℝ) (S : Finset (Fin n)) (h : State G → ℝ) : ℝ :=
  ∑ i ∈ S, mean μ (fun Y => if hi : Available G Y i then
    u i * (h (insertState G Y i hi) - h Y)^2 else 0)

private theorem fiber_death_at (hu : ∀ i, 0 < u i) {B : Finset (Fin n)}
    (X : State G) (h : State G → ℝ) {i : Fin n} (hi : i ∈ B) :
    mean (piR G u B X) (deathAt G h i) =
      mean (piR G u B X) (fun Y => if ha : Available G Y i then
        u i * (h (insertState G Y i ha) - h Y)^2 else 0) := by
  let F := extFiber G B X
  let g (Y : State G) := if Y ∈ F then h Y else 0
  have hins (Y : State G) (ha : Available G Y i) : insertState G Y i ha ∈ F ↔ Y ∈ F := by
    change insertState G Y i ha ∈ extFiber G B X ↔ Y ∈ extFiber G B X
    rw [Smooth.ext_iff, Smooth.ext_iff]
    simp only [inserted_mem]
    constructor <;> intro he j hj <;>
      simpa only [show j ≠ i from fun e => hj (e.symm ▸ hi),false_or] using he j hj
  have herase (Y : State G) : eraseState G Y i ∈ F ↔ Y ∈ F := by
    change eraseState G Y i ∈ extFiber G B X ↔ Y ∈ extFiber G B X
    rw [Smooth.ext_iff,Smooth.ext_iff]
    simp only [Local.erase_val,mem_erase]
    constructor
    · intro he j hj
      exact ⟨fun hy => (he j hj).mp ⟨fun e => hj (e.symm ▸ hi),hy⟩,
        fun hx => ((he j hj).mpr hx).2⟩
    · intro he j hj
      exact ⟨fun hy => (he j hj).mp hy.2,
        fun hx => ⟨fun e => hj (e.symm ▸ hi),(he j hj).mpr hx⟩⟩
  have hdeath (Y : State G) : deathAt G g i Y = if Y ∈ F then deathAt G h i Y else 0 := by
    by_cases hY : Y ∈ F <;> simp [g,deathAt,herase,hY]
  have hbirth (Y : State G) :
      (if ha : Available G Y i then u i * (g (insertState G Y i ha) - g Y)^2 else 0) =
        if Y ∈ F then (if ha : Available G Y i then
          u i * (h (insertState G Y i ha) - h Y)^2 else 0) else 0 := by
    by_cases hY : Y ∈ F <;> by_cases ha : Available G Y i <;> simp [g,hins,hY,ha]
  have he := raw_death G u i g
  rw [raw_eq G u hu,raw_eq G u hu] at he
  have hh := mul_left_cancel₀ (partition_pos G u (fun j => (hu j).le)).ne' he
  simp only [mean,hdeath,hbirth,mul_ite,mul_zero,← sum_filter,filter_univ_mem] at hh
  unfold piR
  rw [fiber_mean,fiber_mean]
  exact congrArg (fun x : ℝ => x / ∑ Y ∈ F, hardCore G u Y) hh

private theorem conditionalBirth_eq (hu : ∀ i, 0 < u i) {B S : Finset (Fin n)} (hS : S ⊆ B)
    (X : State G) (h : State G → ℝ) :
    conditionalBirth G u (piR G u B X) S h = mean (piR G u B X) (death G S h) := by
  unfold conditionalBirth
  calc
    _ = ∑ i ∈ S, mean (piR G u B X) (deathAt G h i) :=
      sum_congr rfl fun i hi => (fiber_death_at G u hu X h (hS hi)).symm
    _ = _ := by
      simp only [mean,death,mul_sum]
      rw [sum_comm]

def tiltDeviation (B J : Finset (Fin n)) (μ h : State G → ℝ) : ℝ :=
  let m := mean μ (fun Y => h Y^2)
  let ξ := fun Y => h Y^2 * μ Y / m
  if m = 0 then 0 else m * ∑ j ∈ J,
    (mean ξ (vacant G (Part.N G B j)) - mean μ (vacant G (Part.N G B j)))^2

private theorem tiltDeviation_eq (B J : Finset (Fin n)) (μ h : State G → ℝ)
    (hm₀ : 0 ≤ mean μ (fun Y => h Y^2)) :
    tiltDeviation G B J μ h = ∑ j ∈ J, pen G B μ h j := by
  let m := mean μ (fun Y => h Y^2)
  change 0 ≤ m at hm₀
  rcases hm₀.eq_or_lt with hm|hm
  · have hm' : mean μ (fun Y => h Y^2) = 0 := hm.symm
    simp [tiltDeviation,pen,hm']
  unfold tiltDeviation
  dsimp only
  rw [if_neg hm.ne',mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pen_eq G B μ h j hm]
  have hf (f : State G → ℝ) :
      mean (fun Y => h Y^2 * μ Y / m) f = mean μ (fun Y => h Y^2 * f Y) / m := by
    unfold mean
    rw [sum_div]
    refine sum_congr rfl fun Y _ => ?_
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm (h Y ^ 2)]
  rw [hf]

/-- Conditional boundary-response estimate for the squared change of vacancy
probabilities under the tilted Gibbs law, with a zero penalty when its mass vanishes. -/
def BoundaryClaim : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (n : ℕ) (G : Graph n) (u : Fin n → ℝ), DegreeLE G d →
        (∀ i, a ≤ u i ∧ u i ≤ 1.05) → ∀ (B : Finset (Fin n)), pseudo G B →
        ∀ R₀ : ℕ, 4 ≤ R₀ → ∀ (X : State G) (h : State G → ℝ),
          let μ := piR G u B X
          let R := B ∩ rim G B R₀
          tiltDeviation G B (cut G B) μ h ≤
            C * (θ^(2*R₀)*conditionalBirth G u μ B h + conditionalBirth G u μ R h)

theorem boundaryClaim : BoundaryClaim := by
  intro d hd a ha ha'
  obtain ⟨K,C,θ,r⟩ := exists_reg hd ha ha'
  let A := 32*C^2*coeff d K/θ^4
  let E := localCost d C
  have hθ := r.hθ
  have hC := r.hC
  have hA : 0 ≤ A := by unfold A; exact div_nonneg (mul_nonneg (by positivity) (coeff_pos _ _)) (by positivity)
  have hE : 0 < E := by unfold E localCost; positivity
  refine ⟨A+E,θ,by linarith,r.hθ,r.hθ',?_⟩
  intro n G u hdeg hu B hb R₀ hR₀ X h μ R
  have hp (i) := r.ha.trans_le (hu i).1
  have hμ := pi_prob G u hp B X
  have h_nonneg (S : Finset (Fin n)) : 0 ≤ mean μ (death G S h) :=
    sum_nonneg fun Y _ => mul_nonneg (hμ.1 Y) (death_nonneg G S h Y)
  rw [tiltDeviation_eq G B (cut G B) μ h (sum_nonneg fun Y _ =>
    mul_nonneg (hμ.1 Y) (sq_nonneg _))]
  rw [conditionalBirth_eq G u hp (Subset.rfl : B ⊆ B) X h,
    conditionalBirth_eq G u hp (inter_subset_left : R ⊆ B) X h]
  let k := R₀ - 2
  have hk : k + 2 = R₀ := by dsimp [k]; omega
  have hdeep : Deep G B R (cut G B) k := by simpa only [hk] using deep_rim G B k
  have he : excess d K C θ k = A * θ^(2*R₀) := by
    have hpow : θ^R₀ = θ^k*θ^2 := by rw [← pow_add,hk]
    unfold A excess
    rw [two_mul,pow_add,hpow]
    field_simp [hθ.ne']
    ring
  refine (Smooth.boundary G u r hdeg hu hb inter_subset_left hdeep h X).trans ?_
  change excess d K C θ k * mean μ (death G B h) + E * mean μ (death G R h) ≤ _
  rw [he,mul_assoc,mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le)
      (mul_nonneg (pow_nonneg hθ.le _) (h_nonneg B)))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (h_nonneg R))

end
end HC_RRG

#print axioms HC_RRG.boundaryClaim
