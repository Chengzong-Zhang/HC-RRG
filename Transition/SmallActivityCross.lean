import Transition.SmallActivityYoung
import Transition.SmallActivityCap
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)
open Part
variable (A : Finset (Fin n)) (L : Fin n → Fin n) (X : State G)

theorem prod_bound (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) (i j : Fin n) :
    |adjProd G u g X i j| ≤ 1.05/2 * (mass G u g X i + mass G u g X j) := by
  simpa using prod_young G u g X hu hu' (τ:=1) zero_lt_one i j

theorem cross_full {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) :
    crossTotal G u g A L X ≤ 1.05*d*Q G u g X := by
  have he (i j) : crossing G u g A L X i j ≤
      1.05/2 * (if G.Adj i j then mass G u g X i + mass G u g X j else 0) := by
    unfold crossing
    split
    next h => rw [if_pos h.1]; exact prod_bound G u g X hu hu' i j
    have hi := mass_nonneg G u g X hu i
    have hj := mass_nonneg G u g X hu j
    split <;> positivity
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j))).trans ?_
  simp only [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (adj_mass G hd _ (mass_nonneg G u g X hu))
    (by norm_num : (0:ℝ) ≤ 1.05/2)).trans_eq (by unfold Q; ring)

theorem cross_cap (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) {b : ℝ}
    (hm : ∀ i, mass G u g X i ≤ b) :
    crossTotal G u g A L X ≤ 1.05*b * cut G A L := by
  unfold crossTotal cut
  rw [← sum_subset (subset_univ A) (fun i _ hi => sum_eq_zero fun j _ => by
    simp [crossing,hi]),mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_subset (subset_univ (Part.N G A i)) (fun j _ hj => sum_eq_zero' G u g A L X hi hj),
    mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj',ha⟩ := mem_filter.mp hj
  by_cases he : L i = L j
  · simp [crossing,he]
  rw [crossing,if_pos ⟨ha,hi,hj',he⟩,if_pos he,mul_one]
  exact (prod_bound G u g X hu hu' i j).trans (by linarith [hm i,hm j])
where
  sum_eq_zero' (G : Graph n) (u : Fin n → ℝ) (g : Field G) (A : Finset (Fin n))
      (L : Fin n → Fin n) (X : State G) {i j : Fin n} (_ : i ∈ A) (hj : j ∉ Part.N G A i) :
      crossing G u g A L X i j = 0 := by
    exact if_neg (fun h => hj (mem_filter.mpr ⟨h.2.2.1,h.1⟩))

def SparseTo (η size : ℝ) :=
  ∀ A : Finset (Fin n), (A.card:ℝ) ≤ size → totalDeg G A ≤ 2*(1+η)*A.card

theorem cross_random {d q r : ℕ} {η ζ size : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (hp : 0 < d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (hw : 0 < W) (hz : 0 < ζ) (ho : Valid G O r η ζ) (hs : SparseTo G η size)
    (hb : Supported G g (ζ/d * size)) (k : ℤ) :
    (∑ σ, crossTotal G u (band G u g W k) A (O σ A) X) ≤
      (2.1*ζ*exp (4*W)) * (level W k ^ 2 * A.card) * Fintype.card (Seed q n) := by
  by_cases ha : (A.card:ℝ) ≤ size
  · have hh : sparse G A η := fun U hu => hs U ((Nat.cast_le.mpr (card_le_card hu)).trans ha)
    refine (sum_le_sum (fun σ _ => cross_cap G u _ A (O σ A) X hu hu'
      (band_cap G u g W hw hu k X))).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (ho.2.2 A hh) (by unfold cap; positivity)).trans_eq
      (by unfold cap; ring)
  have hle := (support_CAP G u g W hw hu k X hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_of_not_ge ha) (show 0 ≤ ζ/d by positivity))
    (show 0 ≤ cap W k by unfold cap; positivity))
  refine (sum_le_sum (fun σ _ => (cross_full G u _ A (O σ A) X hd hu hu').trans
    (mul_le_mul_of_nonneg_left hle (by positivity)))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card (Seed q n):ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : 1.05*(d:ℝ)*(ζ/d*A.card*cap W k) = 1.05*ζ*exp (4*W)*(level W k ^ 2 * A.card) := by
    unfold cap
    field_simp; ring
  rw [he]
  gcongr
  norm_num
end
end Transition.Amp
#print axioms Transition.Amp.cross_random
