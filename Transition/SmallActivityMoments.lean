import Transition.SmallActivityVacant
import Transition.SmallActivityTransfer
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G) (u : Fin n → ℝ)

theorem binary_moments (hu : ∀ i, 0 ≤ u i) (i : Fin n) (a b : ℝ) :
    let ν := hardCore G u
    let p := prob G u i
    let g := fun Y => a + b*spin G i Y
    mean ν g = a+b*p ∧ variance ν g = p*(1-p)*b^2 := by
  let ν := hardCore G u
  let p := prob G u i
  have hp : IsProbability ν :=
    (congrArg (fun S => @IsProbability _ S ν) (Small.stateFintype_eq G)).mpr (hc_prob G u hu)
  have hspin : mean ν (spin G i) = p :=
    congrArg (fun S => @mean _ S ν (spin G i)) (Small.stateFintype_eq G)
  have h (x y : ℝ) : mean ν (fun Y => x + y*spin G i Y) = x+y*p := by
    rw [← hspin]
    simp only [mean,mul_add,mul_left_comm (ν _) y,sum_add_distrib,← sum_mul,← mul_sum,hp.2,one_mul]
  refine ⟨h a b,?_⟩
  have he : (fun Y => (a + b*spin G i Y)^2) =
      (fun Y => a^2 + (2*a*b+b^2)*spin G i Y) := by
    funext Y
    unfold spin
    split <;> ring
  change variance ν (fun Y => a + b*spin G i Y) = p*(1-p)*b^2
  rw [Small.center_norm hp,normSq,h,he,h]
  ring

theorem binary_bound {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ a+b) (hq : 0 < q)
    (hp : q ≤ p) (hv : q ≤ 1-p) :
    q*|b| ≤ a + b*p ∧ q^2*b^2 ≤ p*(1-p)*b^2 := by
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hp hb
    have h₂ := mul_le_mul_of_nonneg_right hv ha
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]; linarith only [h₁,h₂,mul_nonneg hq.le ha]
    · rw [abs_of_nonpos h]; linarith only [h₁,h₂,mul_nonneg hq.le hb]
  · rw [pow_two q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hp hv hq.le (hq.le.trans hp)) (sq_nonneg _)

theorem affine_bound {d : ℕ} {z q a b : ℝ} (hd : ∀ i, (G.neighborSet i).ncard ≤ d)
    (hz : 0 < z) (hu : ∀ i, z ≤ u i ∧ u i ≤ 1.05)
    (hq : 0 < q) (hq' : q ≤ z/3^(d+1)) (hq'' : q ≤ 1/3)
    (i : Fin n) (g : State G → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ a+b) (hz' : i ∉ freeSet G B X → b = 0)
    (he : ∀ Y ∈ extFiber G B X, g Y = a + b*spin G i (freePart G B Y)) :
    let ν := fiberK G (hardCore G u) B X
    q * |b| ≤ mean ν g ∧ q^2*b^2 ≤ variance ν g := by
  let v := restricted G B X u
  have hp (k) := hz.trans_le (hu k).1
  have hv (k) := restricted_nonneg G B X u (fun k => (hp k).le) k
  have hx (k) : v k ≤ 2 := by
    unfold v restricted
    split
    · linarith [(hu k).2]
    · norm_num
  let f Y := a + b * spin G i Y
  have hh := binary_moments G v hv i a b
  dsimp only at hh ⊢
  rw [mean_restricted G B X u hp g f he,variance_restricted G B X u hp g f he,hh.1,hh.2]
  by_cases hi : i ∈ freeSet G B X
  · have ht : q ≤ prob G v i := by
      refine hq'.trans (le_trans ?_ (marginal_floor G v hv hx hd i))
      exact div_le_div_of_nonneg_right (by simpa [v,restricted,hi] using (hu i).1) (by positivity)
    have ht' : q ≤ 1-prob G v i := by
      have hw := (prob_le G v i hv).trans (mul_le_mul_of_nonneg_right (hx i) (vacancy G v i hv).le)
      linarith
    exact binary_bound ha hb hq ht ht'
  · simp [hz' hi,ha]

end
end Transition.Local
#print axioms Transition.Local.affine_bound
