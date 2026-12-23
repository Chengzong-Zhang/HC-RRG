import Transition.SmallActivitySmoothJump
import Transition.SmallActivitySmoothObs
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B : Finset (Fin n)} {i : Fin n} {X Y : State G}

def plus (i : Fin n) (X : State G) :=
  if h : Available G X i then insertState G X i h else X

theorem plus_mem (h : Available G X i) (j : Fin n) :
    j ∈ (plus G i X).val ↔ j = i ∨ j ∈ X.val := by
  rw [plus,dif_pos h,inserted_mem]

theorem plus_fiber (hx : Available G X i) (hy : Available G Y i) (h : Y ∈ extFiber G B X) :
    plus G i Y ∈ extFiber G B (plus G i X) := by
  refine (ext_iff G B _ _).mpr (fun j hj => ?_)
  rw [plus_mem G hy,plus_mem G hx,(ext_iff G B X Y).mp h j hj]

theorem in_plus (hx : Available G X i) (hi : i ∉ B) (h : Y ∈ extFiber G B (plus G i X)) :
    i ∈ Y.val :=
  ((ext_iff G B _ _).mp h i hi).mpr ((plus_mem G hx i).mpr (Or.inl rfl))

theorem avail_vac (hx : Available G X i) (hi : i ∉ B) (h : Y ∈ extFiber G B X) :
    Available G Y i ↔ Disjoint Y.val (Part.N G B i) := by
  rw [available_iff_neighbors,disjoint_left]
  have he := (ext_iff G B X Y).mp h
  constructor
  · exact fun ha j hj hn => ha.2 j hj (mem_filter.mp hn).2
  intro hd
  refine ⟨fun hh => hx.1 ((he i hi).mp hh),fun j hj hadj => ?_⟩
  by_cases hb : j ∈ B
  · exact hd hj (mem_filter.mpr ⟨hb,hadj⟩)
  exact ((available_iff_neighbors G _ _).mp hx).2 j ((he j hb).mp hj) hadj

theorem available_after_removal (Y : State G) (i : Fin n) (hi : i ∈ Y.val) :
    Available G (eraseState G Y i) i := by
  refine (available_iff_neighbors G _ _).mpr ⟨by simp [Local.erase_val],?_⟩
  intro j hj hadj
  rw [Local.erase_val] at hj
  exact (SimpleGraph.isIndepSet_iff _).mp Y.property hi (mem_erase.mp hj).2 hadj.ne hadj

theorem plus_sum (hx : Available G X i) (hi : i ∉ B) (f : State G → ℝ) :
    u i * (∑ Y ∈ extFiber G B X, hardCore G u Y * (vacant G (Part.N G B i) Y * f (plus G i Y))) =
      ∑ Y ∈ extFiber G B (plus G i X), hardCore G u Y * f Y := by
  let A := (extFiber G B X).filter (fun Y => Available G Y i)
  have he : (∑ Y ∈ extFiber G B X, hardCore G u Y * (vacant G (Part.N G B i) Y * f (plus G i Y))) =
      ∑ Y ∈ A, hardCore G u Y * f (plus G i Y) := by
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun Y hy => ?_
    by_cases h : Available G Y i
    · rw [if_pos h,vacant,if_pos ((avail_vac G hx hi hy).mp h),one_mul]
    rw [if_neg h,vacant,if_neg (mt (avail_vac G hx hi hy).mpr h),zero_mul,mul_zero]
  rw [he,mul_sum]
  refine sum_nbij' (plus G i) (fun Y => eraseState G Y i) ?_ ?_ ?_ ?_ ?_
  · intro Y hy
    exact plus_fiber G hx (mem_filter.mp hy).2 (mem_filter.mp hy).1
  · intro Y hy
    refine mem_filter.mpr ⟨(ext_iff G B _ _).mpr ?_,available_after_removal G Y i (in_plus G hx hi hy)⟩
    intro j hj
    rw [Local.erase_val,mem_erase,(ext_iff G B _ _).mp hy j hj,plus_mem G hx]
    by_cases he : j = i
    · subst j
      simp [hx.1]
    simp [he]
  · intro Y hy
    dsimp only
    rw [plus,dif_pos (mem_filter.mp hy).2,eraseState_insert]
  · intro Y hy
    have hm := in_plus G hx hi hy
    dsimp only
    rw [plus,dif_pos (available_after_removal G Y i hm)]
    apply Subtype.ext
    ext j
    rw [inserted_mem,Local.erase_val,mem_erase]
    by_cases hj : j = i <;> simp [hj,hm]
  intro Y hy
  rw [plus,dif_pos (mem_filter.mp hy).2,hardCore_insert,mul_assoc]

theorem plus_law (hu : ∀ i, 0 < u i) (hx : Available G X i) (hi : i ∉ B) (f : State G → ℝ) :
    mean (piR G u B X) (fun Y => vacant G (Part.N G B i) Y * f (plus G i Y)) =
      mean (piR G u B X) (vacant G (Part.N G B i)) * mean (piR G u B (plus G i X)) f := by
  have h1 := plus_sum G u hx hi (fun _ => 1)
  simp only [mul_one] at h1
  have h2 := plus_sum G u hx hi f
  have hm : plus G i X ∈ extFiber G B (plus G i X) := by simp [extFiber]
  have hp : 0 < ∑ Y ∈ extFiber G B (plus G i X), hardCore G u Y :=
    (hardCore_pos G u hu _).trans_le (single_le_sum (fun Y _ => (hardCore_pos G u hu Y).le) hm)
  unfold piR
  rw [fiber_mean,fiber_mean,fiber_mean]
  rw [← h1] at hp
  rw [← h1,← h2,mul_div_mul_left _ _ (hu i).ne']
  rw [div_mul_div_comm,mul_comm (∑ _Y ∈ extFiber G B X, hardCore G u _Y * vacant G (Part.N G B i) _Y)]
  exact (mul_div_mul_right _ _ (pos_of_mul_pos_right hp (hu i).le).ne')
    |>.symm
end
end Transition.Smooth
#print axioms Transition.Smooth.plus_law
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B : Finset (Fin n)} {i : Fin n} {X Y : State G}

def root (B : Finset (Fin n)) (h : State G → ℝ) (X : State G) :=
  √(mean (piR G u B X) (fun Z => h Z^2))
def jump (μ h : State G → ℝ) (i : Fin n) :=
  mean μ (fun Y => (birthGradient G h i Y)^2)
def gate (B : Finset (Fin n)) (i : Fin n) := vacant G (Part.N G B i)

theorem pi_congr (B : Finset (Fin n)) (X : State G) (f g : State G → ℝ)
    (he : ∀ Y ∈ extFiber G B X, f Y = g Y) :
    mean (piR G u B X) f = mean (piR G u B X) g := by
  unfold piR
  rw [fiber_mean,fiber_mean]
  exact congrArg (· / _) (sum_congr rfl fun Y hy => congrArg (_ * ·) (he Y hy))

theorem jump_gate (hx : Available G X i) (hi : i ∉ B) (f : State G → ℝ) :
    jump G (piR G u B X) f i = mean (piR G u B X) (fun Y =>
      gate G B i Y * (f (plus G i Y) - f Y)^2) := by
  refine pi_congr G u B X _ _ (fun Y hy => ?_)
  by_cases ha : Available G Y i
  · simp only [birthGradient,dif_pos ha,gate,vacant,if_pos ((avail_vac G hx hi hy).mp ha),plus,one_mul]
  simp only [birthGradient,dif_neg ha,gate,vacant,if_neg (mt (avail_vac G hx hi hy).mpr ha),
    zero_mul,zero_pow (by decide : 2 ≠ 0)]

theorem root_const (h : State G → ℝ) (he : Y ∈ extFiber G B X) :
    root G u B h Y = root G u B h X := by
  rw [root,pi_const G u B he,root]

theorem root_jump (hu : ∀ i, 0 < u i) (hx : Available G X i) (hi : i ∉ B) (h : State G → ℝ) :
    let μ := piR G u B X
    let A := gate G B i
    jump G μ (root G u B h) i =
      (√(mean μ (fun Y => A Y * h (plus G i Y)^2)) -
        √(mean μ A * mean μ (fun Y => h Y^2)))^2 := by
  intro μ A
  let r := root G u B h
  have hq : 0 ≤ mean μ A := sum_nonneg fun Y _ => mul_nonneg ((pi_prob G u hu B X).1 Y)
    (by unfold A gate vacant;split <;> norm_num)
  have he : mean μ (fun Y => A Y * h (plus G i Y)^2) =
      mean μ A * mean (piR G u B (plus G i X)) (fun Y => h Y^2) :=
    plus_law G u hu hx hi (fun Y => h Y^2)
  rw [he,sqrt_mul hq,sqrt_mul hq,← mul_sub,mul_pow,sq_sqrt hq]
  change jump G (piR G u B X) r i = mean μ A * (r (plus G i X)-r X)^2
  rw [jump_gate G u hx hi]
  refine Eq.trans (b := mean μ (fun Y => A Y * (r (plus G i X)-r X)^2)) ?_ ?_
  · refine pi_congr G u B X _ _ (fun Y hy => ?_)
    by_cases ha : Available G Y i
    · unfold r
      rw [root_const G u h hy,root_const G u h (plus_fiber G hx ha hy)]
    simp only [A,gate,vacant,if_neg (mt (avail_vac G hx hi hy).mpr ha),zero_mul]
  simp only [mean,← mul_assoc,sum_mul]

theorem root_reverse (hu : ∀ i, 0 < u i) (hx : Available G X i) (hi : i ∉ B) (h : State G → ℝ) :
    let μ := piR G u B X
    let A := gate G B i
    (√(mean μ (fun Y => A Y * h (plus G i Y)^2)) -
      √(mean μ (fun Y => h Y^2 * A Y)))^2 ≤ jump G μ h i := by
  intro μ A
  let ρ (Y) := μ Y * A Y
  have hp (Y) : 0 ≤ ρ Y := mul_nonneg ((pi_prob G u hu B X).1 Y)
    (by unfold A gate vacant;split <;> norm_num)
  have hr := reverse_square ρ hp (fun Y => h (plus G i Y)) h
  rw [jump_gate G u hx hi]
  change _ ≤ mean μ (fun Y => A Y * (h (plus G i Y)-h Y)^2)
  have he : mean μ (fun Y => h Y^2 * A Y) = mean μ (fun Y => A Y * h Y^2) := by
    simp only [mul_comm (h _ ^ 2)]
  rw [he]
  simpa only [P8Hardcore.normSq,ρ,mean,mul_assoc] using hr
end
end Transition.Smooth
#print axioms Transition.Smooth.root_jump
#print axioms Transition.Smooth.root_reverse
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B : Finset (Fin n)} {i : Fin n} {X : State G}

theorem sq_div {x m q D : ℝ} (hx : 0 ≤ x) (hm : x ≤ m) (hq : 0 ≤ q)
    (hD : 0 ≤ D) (hd : 1 ≤ D * q) :
    (√x - √(q*m))^2 ≤ D * ((x - m*q)^2 / m) := by
  rcases (hx.trans hm).eq_or_lt with he|he
  · have hh := hx.antisymm (hm.trans he.ge)
    rw [← he,← hh,mul_zero]
    simp
  rw [← mul_div_assoc,le_div_iff₀ he]
  let t := (√x - √(q*m))^2
  have h1 : t*m ≤ D*(t*(q*m)) := by
    have h := le_mul_of_one_le_left (mul_nonneg (show 0 ≤ t from sq_nonneg _) he.le) hd
    exact h.trans_eq (by ring)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hD)
  have h2 : q*m ≤ (√x + √(q*m))^2 := by
    rw [add_sq,sq_sqrt hx,sq_sqrt (mul_nonneg hq he.le)]
    exact le_add_of_nonneg_left (by positivity)
  refine (mul_le_mul_of_nonneg_left h2 (show 0 ≤ t from sq_nonneg _)).trans_eq ?_
  unfold t
  rw [← mul_pow,show ∀ x y : ℝ, (x-y)*(x+y) = x^2-y^2 from fun x y => by ring,sq_sqrt hx,sq_sqrt (mul_nonneg hq he.le),mul_comm q]

theorem pen_bound (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (B : Finset (Fin n)) (i : Fin n) (X : State G) (h : State G → ℝ) :
    let μ := piR G u B X
    let A := gate G B i
    (√(mean μ (fun Y => h Y^2 * A Y)) - √(mean μ A * mean μ (fun Y => h Y^2)))^2 ≤
      3^d * ((covAt G μ (fun Y => h Y^2) (gate G B i))^2 / mean μ (fun Y => h Y^2)) := by
  intro μ A
  have hp := pi_prob G u hu B X
  have ha (Y) : 0 ≤ A Y ∧ A Y ≤ 1 := by unfold A gate vacant;split <;> norm_num
  have hq : 0 ≤ mean μ A := sum_nonneg fun Y _ => mul_nonneg (hp.1 Y) (ha Y).1
  have hd' : 1 ≤ 3^d * mean μ A := (vac_floor G u hu hu' (filter_subset _ _ :
      Part.N G B i ⊆ B) X).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (deg_bound G B hd i)) hq)
  exact sq_div (sum_nonneg fun Y _ => mul_nonneg (hp.1 Y) (mul_nonneg (sq_nonneg _) (ha Y).1))
    (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg _) (ha Y).2) (hp.1 Y)) hq (by positivity) hd'

theorem jump_none (hi : ¬ ∃ Y ∈ extFiber G B X, Available G Y i) (f : State G → ℝ) :
    jump G (piR G u B X) f i = 0 := by
  unfold jump mean
  refine sum_eq_zero fun Y _ => ?_
  by_cases hy : Y ∈ extFiber G B X
  · have ha : ¬ Available G Y i := fun h => hi ⟨Y,hy,h⟩
    simp [birthGradient,ha]
  simp [piR,fiberK,hy]

theorem jump_in (hi : i ∈ B) (h : State G → ℝ) (X : State G) :
    birthGradient G (root G u B h) i X = 0 := by
  unfold birthGradient
  split
  · rename_i ha
    have he : insertState G X i ha ∈ extFiber G B X :=
      (ext_iff G B _ _).mpr fun j hj => (insert_flip G ha j (fun h => hj (h ▸ hi))).symm
    exact sub_eq_zero.mpr (root_const G u h he)
  rfl

theorem jump_near (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (hi : i ∉ B) (h : State G → ℝ) (X : State G) :
    let μ := piR G u B X
    jump G μ (root G u B h) i ≤ 2*jump G μ h i + 2*3^d * ((covAt G μ (fun Y => h Y^2) (gate G B i))^2 / mean μ (fun Y => h Y^2)) := by
  dsimp only
  by_cases ha : ∃ Y ∈ extFiber G B X, Available G Y i
  · obtain ⟨Y,hy,ha⟩ := ha
    rw [← pi_const G u B hy,root_jump G u hu ha hi h]
    let μ := piR G u B Y
    let A := gate G B i
    have hh (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
      linarith only [sq_nonneg (x-2*y+z)]
    exact (hh _ (√(mean μ (fun W => h W^2 * A W))) _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (root_reverse G u hu ha hi h) (by norm_num))
        ((mul_le_mul_of_nonneg_left (pen_bound G u hd hu hu' B i Y h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
          (mul_assoc _ _ _).symm))
  rw [jump_none G u ha,jump_none G u ha,mul_zero,zero_add]
  exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (sum_nonneg fun Y _ =>
    mul_nonneg ((pi_prob G u hu B X).1 Y) (sq_nonneg _)))

theorem jump_far (hu : ∀ i, 0 < u i) (hi : i ∉ B) (hn : Part.N G B i = ∅)
    (h : State G → ℝ) (X : State G) :
    jump G (piR G u B X) (root G u B h) i ≤ jump G (piR G u B X) h i := by
  by_cases ha : ∃ Y ∈ extFiber G B X, Available G Y i
  · obtain ⟨Y,hy,ha⟩ := ha
    rw [← pi_const G u B hy,root_jump G u hu ha hi h]
    have he (Y) : gate G B i Y = 1 := by simp [gate,hn,vacant]
    have hv : mean (piR G u B Y) (gate G B i) = 1 := by
      simp only [mean,he,mul_one,(pi_prob G u hu B Y).2]
    rw [hv,one_mul]
    simpa only [he,mul_one] using root_reverse G u hu ha hi h
  rw [jump_none G u ha,jump_none G u ha]
end
end Transition.Smooth
#print axioms Transition.Smooth.jump_in
#print axioms Transition.Smooth.jump_near
#print axioms Transition.Smooth.jump_far