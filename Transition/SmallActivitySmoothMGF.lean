import Transition.SmallActivitySmoothResponse
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B R J : Finset (Fin n)} {k : ℕ}

def coeff (d : ℕ) (K : ℝ) := (costVac d)^2 * (((d:ℝ)+1)^2)^2 * K^2 * ((d:ℝ)+1)^2
theorem coeff_pos (d : ℕ) (K : ℝ) : 0 ≤ coeff d K := by unfold coeff;positivity
theorem norm_pos (J : Finset (Fin n)) (b : Fin n → ℝ) : 0 ≤ normSq J b :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem response_lip (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) (hr : pseudo G R)
    (h : Deep G B R J k) (b : Fin n → ℝ) :
    Lip G B (step (piR G u R) (obs G B J b)) (coeff d K * (θ^k)^2 * normSq J b) := by
  intro X
  obtain ⟨m,hm,hb⟩ := pi_cov G u r hd hu hr X
  have hp (i) := r.ha.trans_le (hu i).1
  let v := inc G B J b
  let w := row G k m v
  let E (i) := costVac d * ∑ z ∈ ball G 2 i, w z
  refine le_trans (b := ∑ i ∈ B, E i ^ 2) (sum_le_sum fun i hi =>
    change_flip G _ (fun Y hf => response G u hm hb b hp (fun j => (hu j).2) hd h hi hf)) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _)) ?_
  simp only [E,mul_pow,← mul_sum]
  have h1 : (∑ z, w z ^ 2) ≤ (K*θ^k)^2 * ∑ i, v i ^ 2 := hm.2.2 k v
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (inc_sq G hd B J b) (sq_nonneg _))
  have h3 := (ball_sq G hd 2 w).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg (costVac d))).trans_eq (by unfold coeff;ring)

theorem subgauss (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) (hb : pseudo G B) (hr : R ⊆ B)
    (h : Deep G B R J k) (b : Fin n → ℝ) (X : State G) :
    let F := obs G B J b
    let P := piR G u R
    let μ := piR G u B X
    Centered μ (fun Y => step P F Y - mean μ F) (4*C*(coeff d K * (θ^k)^2 * normSq J b)) ∧
    ∀ Y, Centered (P Y) (fun Z => F Z - step P F Z) (4*C*(((d:ℝ)+1)^2 * normSq J b)) := by
  intro F P μ
  have hp (i) := r.ha.trans_le (hu i).1
  have hμ := hardCore_pos G u hp
  have hP := fiber_kernel G _ R hμ
  have hh := sub_pseudo G hb hr
  have hn := norm_pos J b
  constructor
  · have he : mean μ (step P F) = mean μ F := mean_step hP (fiber_restrict G _ B X hr) _
    rw [← he]
    exact pi_gauss G u r hd hu hb X _ (mul_nonneg (mul_nonneg (coeff_pos _ _) (sq_nonneg _)) hn)
      (response_lip G u r hd hu hh h b)
  intro Y t
  have hv := pi_gauss G u r hd hu hh Y F (mul_nonneg (sq_nonneg _) hn)
    (obs_lip G hd B R J b) t
  refine le_trans (le_of_eq ?_) hv
  apply congrArg Real.log
  unfold Z mean
  refine sum_congr rfl fun W _ => ?_
  by_cases hw : W ∈ extFiber G R Y
  · unfold step P
    dsimp only
    rw [pi_const G u R hw]
  simp [P,piR,fiberK,hw]
end
end Transition.Smooth
#print axioms Transition.Smooth.subgauss
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B R J : Finset (Fin n)} {k : ℕ}

def excess (d : ℕ) (K C θ : ℝ) (k : ℕ) := 32*C^2*coeff d K*(θ^k)^2
def localCost (d : ℕ) (C : ℝ) := 32*C^2*((d:ℝ)+1)^2
def deviation (B : Finset (Fin n)) (μ h : State G → ℝ) (j : Fin n) :=
  covAt G μ (fun Y => h Y^2) (vacant G (Part.N G B j))

def pen (B : Finset (Fin n)) (μ h : State G → ℝ) (j : Fin n) :=
  (deviation G B μ h j)^2 / mean μ (fun Y => h Y^2)

theorem pen_eq (B : Finset (Fin n)) (μ h : State G → ℝ) (j : Fin n)
    (hm : 0 < mean μ (fun Y => h Y^2)) :
    let m := mean μ (fun Y => h Y^2)
    let v := vacant G (Part.N G B j)
    pen G B μ h j = m * (mean μ (fun Y => h Y^2 * v Y) / m - mean μ v)^2 := by
  dsimp only [pen,deviation,covAt]
  field_simp
  ring

theorem transport_obs (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) (hb : pseudo G B) (hr : R ⊆ B)
    (hdp : Deep G B R J k) (h : State G → ℝ) (b : Fin n → ℝ) (X : State G) :
    let μ := piR G u B X
    (covAt G μ (fun Y => h Y^2) (obs G B J b))^2 ≤
      mean μ (fun Y => h Y^2) * normSq J b *
        (excess d K C θ k * mean μ (death G B h) + localCost d C * mean μ (death G R h)) := by
  intro μ
  let P := piR G u R
  let H := fun Y => h Y^2
  have hp (i) := r.ha.trans_le (hu i).1
  have hμ : IsProbability μ := pi_prob G u hp B X
  have hP : IsKernel P := fiber_kernel G _ R (hardCore_pos G u hp)
  have hv : IsReversible μ P := fiber_restrict G _ B X hr
  have hm : 0 ≤ mean μ H := sum_nonneg fun Y _ => mul_nonneg (hμ.1 Y) (sq_nonneg _)
  have hn := norm_pos J b
  have hC := r.hC
  have hK := coeff_pos d K
  obtain ⟨h₁,h₂⟩ := subgauss G u r hd hu hb hr hdp b X
  have hB : 0 ≤ 4*C*(((d:ℝ)+1)^2 * normSq J b) := by positivity
  have hD : 0 ≤ 4*C*(coeff d K * (θ^k)^2 * normSq J b) := by positivity
  have ht := transport_split μ (obs G B J b) hμ H (fun _ => sq_nonneg _) P hP hv hB hD h₁ h₂
  have hl : mean μ (fun Y => phiEnt (P Y) H) ≤ C * mean μ (death G R h) := by
    rw [← mean_step hP hv (death G R h)]
    rw [mean,mean,mul_sum]
    refine sum_le_sum fun Y _ => ?_
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (pi_lsi G u r hd hu (sub_pseudo G hb hr) Y h) (hμ.1 Y)
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (pi_lsi G u r hd hu hb X h) hD)
      (mul_le_mul_of_nonneg_left hl hB)) (mul_nonneg (by norm_num) hm)).trans_eq ?_)
  unfold excess localCost H μ
  ring

theorem proj (μ h : State G → ℝ) (B J : Finset (Fin n)) (b : Fin n → ℝ) :
    covAt G μ (fun Y => h Y^2) (obs G B J b) = ∑ j ∈ J, b j * deviation G B μ h j := by
  unfold deviation covAt obs mean
  simp only [mul_sum,mul_sub,sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_comm (s := (univ : Finset (State G))) (t := J)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem boundary (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) (hb : pseudo G B) (hr : R ⊆ B)
    (hdp : Deep G B R J k) (h : State G → ℝ) (X : State G) :
    let μ := piR G u B X
    (∑ j ∈ J, pen G B μ h j) ≤ excess d K C θ k * mean μ (death G B h) +
      localCost d C * mean μ (death G R h) := by
  intro μ
  let b := deviation G B μ h
  let m := mean μ (fun Y => h Y^2)
  let t := excess d K C θ k * mean μ (death G B h) + localCost d C * mean μ (death G R h)
  have hp := pi_prob G u (fun i => r.ha.trans_le (hu i).1) B X
  have hn (S) : 0 ≤ mean μ (death G S h) := sum_nonneg fun Y _ =>
    mul_nonneg (hp.1 Y) (sum_nonneg fun _ _ => sq_nonneg _)
  have ht : 0 ≤ t := by
    have hK := coeff_pos d K
    unfold t excess localCost
    exact add_nonneg (mul_nonneg (by positivity) (hn B)) (mul_nonneg (by positivity) (hn R))
  have hm : 0 ≤ m := sum_nonneg fun Y _ => mul_nonneg (hp.1 Y) (sq_nonneg _)
  unfold pen
  rw [← sum_div]
  change normSq J b / m ≤ t
  rcases hm.eq_or_lt with hh|hh
  · rw [← hh,div_zero];exact ht
  rw [div_le_iff₀ hh]
  rcases (norm_pos J b).eq_or_lt with he|he
  · rw [← he];exact mul_nonneg ht hh.le
  have hv := transport_obs G u r hd hu hb hr hdp h b X
  have hz : covAt G μ (fun Y => h Y^2) (obs G B J b) = normSq J b := by
    rw [proj]
    exact sum_congr rfl fun _ _ => (sq _).symm
  change covAt G μ (fun Y => h Y^2) (obs G B J b) ^ 2 ≤ m * normSq J b * t at hv
  rw [hz,sq] at hv
  exact le_of_mul_le_mul_left (hv.trans_eq (by ring)) he
end
end Transition.Smooth
#print axioms Transition.Smooth.pen_eq
#print axioms Transition.Smooth.boundary