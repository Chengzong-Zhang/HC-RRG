import Transition.GeometryVacancyFineHitTotals
import Transition.GeometryVacancyRaw
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}


def R (d : ℕ) (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ) (i : Fin n) :=
  min (raw G H w i) (M₀ d)

def Scores (d : ℕ) (G : Graph n) (H Y : Finset (Fin n)) (w : Fin n → ℝ) :=
  let z := exp (-Vacancy.mass d w)
  let f := R d G H w
  |(d:ℝ)*((∑ i, f i)/n)-d*z| ≤ power d (-0.243) ∧
  (d:ℝ)*((∑ i, (f i)^2)/n) ≤ power d (-0.492) ∧
  d*z*unoccupied d Y w-power d (-0.243) ≤
    (d:ℝ)*((∑ i, f i * min (degreeInto G Y i:ℝ) (20*L d))/n)

theorem sum_scores (r : Large d) (G : Graph n) (H Y : Finset (Fin n)) (w : Fin n → ℝ) :
    let f := R d G H w
    (∑ i, f i) = obs G H Y w (mean (M₀ d)) ∧
    (∑ i, (f i)^2) = obs G H Y w (square (M₀ d)) ∧
    (∑ i, f i * min (degreeInto G Y i:ℝ) (20*L d)) = obs G H Y w (test (M₀ d) (20*L d)) := by
  intro f
  have hm : 0 ≤ M₀ d := rpow_nonneg r.hp.le _
  refine ⟨raw_trimmed _ _ _ hm,?_,?_⟩
  · unfold obs square
    rw [← outside_sum H (fun i => (min (vertexVacancy G w i) (M₀ d))^2)]
    refine sum_congr rfl fun i _ => ?_
    unfold f R raw
    split <;> simp [vertexVacancy,min_eq_left hm]
  · unfold obs test
    rw [← outside_sum H (fun i => min (vertexVacancy G w i) (M₀ d)*
        min (degreeInto G Y i:ℝ) (20*L d))]
    refine sum_congr rfl fun i _ => ?_
    unfold f R raw
    split <;> simp [vertexVacancy,min_eq_left hm]

theorem shift (r : Large d) (x : ℝ) : d*power d x = power d (1+x) := by
  unfold power
  rw [rpow_add r.hp,rpow_one]

theorem scores (r : Large d) (hn : 0 < n)
    (hG : ∀ i, (G.neighborSet i).ncard = d) (hc : CriticalCut 1000 (1/2) d G)
    (hs : (H.card:ℝ) ≤ 2*N n d*L d^4) (hy : Y ⊆ H) (hy' : (d:ℝ)*Y.card ≤ 3*L d*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) (hsw : ∀ i ∉ H, w i = 0)
    (ha : 0.9999992*L d ≤ Vacancy.mass d w) (ha' : Vacancy.mass d w ≤ 3*L d)
    (hg : Event d n G) : Scores d G H Y w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := aggregates r hn hG hc hs hy hy' hw hsw ha ha' hg
  obtain ⟨he₁,he₂,he₃⟩ := sum_scores r G H Y w
  have hp : 0 < (n:ℝ) := by positivity
  have hd := r.hp
  have h₅ := shift r (-1.243)
  have h₆ := shift r (-1.492)
  rw [show (1+-1.243:ℝ) = -0.243 by norm_num] at h₅
  rw [show (1+-1.492:ℝ) = -0.492 by norm_num] at h₆
  unfold Scores
  dsimp only
  rw [he₁,he₂,he₃,← h₅,← h₆,abs_le]
  have hu := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans h₁)) hd.le
  have hv := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr (h₂.trans_eq (mul_comm _ _))) hd.le
  have ht := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans h₄)) hd.le
  exact ⟨⟨by linarith only [hu],by linarith only [hv]⟩,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr (h₃.trans_eq (mul_comm _ _))) hd.le,
    by linarith only [ht]⟩

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.scores
