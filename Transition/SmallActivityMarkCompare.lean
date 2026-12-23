import Transition.SmallActivityMarkCost
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)

theorem two_squares {x y z : ℝ} (he : x = y+z) :
    x^2 ≤ 2*y^2+2*z^2 ∧ y^2 ≤ 2*x^2+2*z^2 := by
  constructor
  · rw [he];linarith only [sq_nonneg (y-z)]
  rw [show y = x-z by linarith only [he]]
  linarith only [sq_nonneg (x+z)]

theorem compare_pair {S : Type} [Fintype S] (μ : S → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (a b c : S → Fin n → ℝ) (A : Finset (Fin n))
    (hp : ∀ x i, 0 ≤ c x i) (hh : ∀ x i, a x i ≤ 2*b x i + c x i) :
    mean μ (fun x => ∑ i ∈ A, a x i) ≤
      2*mean μ (fun x => ∑ i ∈ A, b x i) + mean μ (fun x => ∑ i, c x i) := by
  unfold mean
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (2:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hμ x)
  refine le_trans (sum_le_sum fun i _ => hh x i) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => hp x i))

theorem mark_transfer (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    {C : ℝ} (hC : 0 ≤ C) (hr : RatioUpper G f C) (v : State G → ℝ) (S : Finset (Fin n)) :
    let w := fun X => f X * v X
    D G u S w ≤ 2*atSet G u f S v + 2*C*Dir G u f v ∧
      atSet G u f S v ≤ 2*D G u S w + 2*C*Dir G u f v := by
  intro w
  let a X i := u i*(birthGradient G w i X)^2
  let b X i := u i*(v X*birthGradient G f i X)^2
  let c X i := if hi : Available G X i then
    2*C*(u i*f X*f (insertState G X i hi)*(v (insertState G X i hi)-v X)^2) else 0
  have hc (X i) : 0 ≤ c X i := by
    unfold c
    split
    · rename_i hi
      have ha := hu i
      have hb := hf X
      have hd := hf (insertState G X i hi)
      positivity
    exact le_rfl
  have he : 2*C*Dir G u f v = mean (hardCore G u) (fun X => ∑ i, c X i) := by
    rw [Dir,mean,mean,mul_sum]
    refine sum_congr rfl fun X _ => ?_
    dsimp only
    rw [mul_left_comm (2*C),mul_sum]
    apply congrArg (hardCore G u X * ·)
    refine sum_congr rfl fun i _ => ?_
    unfold c
    split <;> simp
  have hh (X i) : a X i ≤ 2*b X i+c X i ∧ b X i ≤ 2*a X i+c X i := by
    by_cases hi : Available G X i
    · let Y := insertState G X i hi
      let z := f Y*(v Y-v X)
      have hv : birthGradient G w i X = v X*birthGradient G f i X + z := by
        simp only [birthGradient,dif_pos hi,w,z,Y]
        ring
      have hz : 2*u i*z^2 ≤ c X i := by
        have hr' : f Y ≤ C * f X := (div_le_iff₀ (hf X)).mp (hr X i hi)
        unfold c
        rw [dif_pos hi]
        change 2*u i*(f Y*(v Y-v X))^2 ≤ 2*C*(u i*f X*f Y*(v Y-v X)^2)
        have hh := mul_le_mul_of_nonneg_right hr' (mul_nonneg
          (mul_nonneg (hu i).le (hf Y).le) (sq_nonneg (v Y-v X)))
        linarith only [hh]
      obtain ⟨h1,h2⟩ := two_squares hv
      unfold a b
      constructor
      · linarith only [mul_le_mul_of_nonneg_left h1 (hu i).le,hz]
      linarith only [mul_le_mul_of_nonneg_left h2 (hu i).le,hz]
    simp [a,b,c,birthGradient,hi]
  rw [D_grad G u hu,atSet_eq G u f hu hf,he]
  exact ⟨compare_pair _ (fun X => (hardCore_pos G u hu X).le) a b c S hc (fun X i => (hh X i).1),
    compare_pair _ (fun X => (hardCore_pos G u hu X).le) b a c S hc (fun X i => (hh X i).2)⟩

theorem transfer (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (hs : Admissible G u f θ)
    {C : ℝ} (hC : 0 ≤ C) (hr : RatioUpper G f C) (S : Finset (Fin n) → Finset (Fin n)) :
    Dsum G u f θ S ≤ 2*U G u f θ S + 4*C*θ*J G u f ∧
      U G u f θ S ≤ 2*Dsum G u f θ S + 4*C*θ*J G u f := by
  have h M := mark_transfer G u f hu hf hC hr (p G u f θ M) (S M)
  have he : 2*C*(∑ M, Dir G u f (p G u f θ M)) ≤ 4*C*θ*J G u f :=
    (mul_le_mul_of_nonneg_left (cost G u f hu hf hs) (by positivity : 0 ≤ 2*C)).trans_eq (by ring)
  unfold Dsum U
  constructor
  · refine le_trans ?_ (add_le_add le_rfl he)
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun M _ => (h M).1
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun M _ => (h M).2
end
end Transition.RandomMark
#print axioms Transition.RandomMark.transfer
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)
variable (t : State G → ℝ) {P C b α : ℝ} {L : ℕ}

def Smoothing (L : ℕ) (P : ℝ) :=
  ∀ B, pseudo G B → ∀ h, birthEnergy G u (root G u B h) ≤
    D G u Bᶜ h + (1/2)*D G u B h + P*D G u (rim G B L) h

def layer (G : Graph n) (L : ℕ) (B : Finset (Fin n) → Finset (Fin n)) :=
  fun M => rim G (B M) L

theorem layer_sum (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (ht : Equation G u f t)
    (hs : Admissible G u f θ) (hsm : Smoothing G u L P) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ c)
    (B : Finset (Fin n) → Finset (Fin n))
    (hb : ∀ M, pseudo G (B M) ∧ ((B M).card:ℝ) ≤ b*M.card) :
    Dsum G u f θ B ≤ 4*θ*J G u f + 2*P*Dsum G u f θ (layer G L B) + 4*c*b*θ*A G u f := by
  have hm (M) : 0 ≤ mean (hardCore G u) (fun X => g G u f θ M X^2) :=
    sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le (sq_nonneg _)
  have h1 : (∑ M, ((B M).card:ℝ)*mean (hardCore G u) (fun X => g G u f θ M X^2)) ≤
      b*(θ*A G u f) := by
    rw [← card_mass G u f hu hf hs,mul_sum]
    exact sum_le_sum fun M _ => by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (hb M).2 (hm M)
  have h2 := cost G u f hu hf hs
  refine le_trans (b := 2*(∑ M, Dir G u f (p G u f θ M)) +
    2*P*Dsum G u f θ (layer G L B) +
    4*c*(∑ M, ((B M).card:ℝ)*mean (hardCore G u) (fun X => g G u f θ M X^2))) ?_ ?_
  · unfold Dsum
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun M _ => ?_
    rw [← mul_assoc (4*c)]
    exact picone_layer G u f t hu hf ht hc he (B M) (p G u f θ M) (hsm _ (hb M).1)
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*c)]

def baseError (P C : ℝ) := (8+4*C+16*P*C)*C

theorem layer_bound (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (ht : Equation G u f t)
    (hs : Admissible G u f θ) (hsm : Smoothing G u L P) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (ha : 0 ≤ α) (hr : RatioUpper G f C) (hj : J G u f ≤ C*A G u f)
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ 2*C*α)
    (B : Finset (Fin n) → Finset (Fin n))
    (hb : ∀ M, pseudo G (B M) ∧ ((B M).card:ℝ) ≤ b*M.card) :
    U G u f θ B ≤ 8*P*U G u f θ (layer G L B) +
      (baseError P C+16*C*b*α)*θ*A G u f := by
  have h1 := layer_sum G u f t hu hf ht hs hsm (by positivity : 0 ≤ 2*C*α) he B hb
  have h2 := (transfer G u f hu hf hs hC hr B).2
  have h3 := (transfer G u f hu hf hs hC hr (layer G L B)).1
  have h4 := hs.1
  have h5 := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (8+4*C+16*P*C)*θ)
  unfold baseError
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hP,h5]
end
end Transition.RandomMark
#print axioms Transition.RandomMark.layer_bound