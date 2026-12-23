import Transition.GeometryVacancyRange
import Transition.GeometryVacancyTiny

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

def y (d : ℕ) (β : ℝ) := power d (-(β/100))

theorem y_small (hβ : 0 < β) : ∀ᶠ d in atTop, y d β ≤ 0.01 := by
  filter_upwards [(neg_power_limit (by positivity : 0 < β/100)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 0.01))] with d hd
  exact le_of_lt hd

theorem tiny_y (r : Ready d β) : tiny d β ≤ y d β^2 := by
  unfold y tiny power
  rw [sq,← rpow_add r.hp]
  exact rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])

theorem floor_ok (r : Ready d β) : ∀ᶠ n in atTop, 1 ≤ y d β^2*N n d := by
  have hp : 0 < y d β := rpow_pos_of_pos r.hp _
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (d/(y d β)^2))
  filter_upwards [hh] with n hn
  unfold N
  rw [← mul_div_assoc,one_le_div r.hp,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hn

theorem hit_fraction (r : Ready d β) (hn : 1 ≤ y d β^2*N n d)
    (hY : Y.card = ⌊y d β*N n d⌋₊) :
    n*(y d β-y d β^2) ≤ d*(Y.card:ℝ) := by
  have hh := Nat.lt_floor_add_one (y d β*N n d)
  rw [← hY] at hh
  have h₁ : (y d β-y d β^2)*N n d ≤ Y.card := by linarith only [hn,hh]
  rw [N,← mul_div_assoc,div_le_iff₀ r.hp,mul_comm _ (n:ℝ),mul_comm _ (d:ℝ)] at h₁
  exact h₁

theorem wmean_range (Y : Finset (Fin n)) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) :
    0.486 ≤ 1-wMean Y w ∧ 1-wMean Y w ≤ 1 := by
  have h : 0 ≤ wMean Y w := div_nonneg (sum_nonneg fun i _ => (hw i).1) (Nat.cast_nonneg _)
  have h' : wMean Y w ≤ 0.514 := by
    rcases eq_or_ne Y.card 0 with hy|hy
    · simp [wMean,card_eq_zero.mp hy]
      <;> norm_num
    unfold wMean
    apply (div_le_iff₀ (by positivity : 0 < (Y.card:ℝ))).mpr
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (s:=Y) (fun i _ => (hw i).2)
  constructor <;> linarith

theorem hit_weight (r : Ready d β) (hn : 1 ≤ y d β^2*N n d)
    (hH : H.card < n) (hY : Y.card = ⌊y d β*N n d⌋₊) (hy : Y ⊆ H)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514)
    {a : ℝ} (ha : 0 ≤ a) (hout : ∀ i ∈ Y, a*d ≤ (d:ℝ)-degreeInto G H i)
    (hv : 0 ≤ slotHits G d H Y w) :
    a*(y d β-y d β^2)*(1-wMean Y w) ≤ d*slotHits G d H Y w := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hp
  have hm : 0 ≤ 1-wMean Y w := by linarith [(wmean_range Y hw).1]
  have hh := mul_le_mul_of_nonneg_right (hit_fraction r hn hY) (mul_nonneg ha hm)
  have hh' := slot_hits_bound r.hd hH hy hw ha hout
  linarith only [hh,hh',(by positivity : 0 ≤ (H.card:ℝ)*(d*slotHits G d H Y w))]

theorem hit_large (r : Ready d β) (hs : y d β ≤ 0.01) (hn : 1 ≤ y d β^2*N n d)
    (hH : H.card < n) (hY : Y.card = ⌊y d β*N n d⌋₊) (hy : Y ⊆ H)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514)
    (hout : ∀ i ∈ Y, (1-y d β)*d ≤ (d:ℝ)-degreeInto G H i)
    (hv : 0 ≤ slotHits G d H Y w) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hv' : slotHits G d H Y w ≤ q) :
    y d β*(1-wMean Y w-3*y d β)*q^d ≤ hitMean d q (slotHits G d H Y w) := by
  have hy' : 0 < y d β := rpow_pos_of_pos r.hp _
  obtain ⟨h₀,h₁⟩ := wmean_range Y hw
  have hh := hit_weight r hn hH hY hy hw (by linarith) hout hv
  let a := y d β*(1-wMean Y w-2*y d β)
  have ha : 0 ≤ a := mul_nonneg hy'.le (by linarith)
  have ha' : a ≤ d*slotHits G d H Y w := by
    unfold a
    linarith only [hh,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (y d β)),
      mul_nonneg (pow_nonneg hy'.le 3) (show 0 ≤ 1-wMean Y w by linarith)]
  refine le_trans ?_ (hit_lower hq hq' hv hv' ha ha')
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq.le d)
  have hh' : a ≤ y d β := mul_le_of_le_one_right hy'.le (by linarith)
  have h₂ := pow_le_pow_left₀ ha hh' 2
  unfold a at *
  linarith only [h₂]
end
end Transition.Vacancy
#print axioms Transition.Vacancy.hit_large
