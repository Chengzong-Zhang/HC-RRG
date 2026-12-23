import Transition.SmallActivityLog
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000

def pair (z : ℝ) : Finset ℤ := {⌊z⌋,⌊z⌋+1}

theorem pair_card (z : ℝ) : (pair z).card = 2 := by simp [pair]

theorem outside_pair (z : ℝ) {k : ℤ} (h : k ∉ pair z) : chi (z-k) = 0 := by
  simp only [pair,mem_insert,mem_singleton,not_or] at h
  apply chi_zero
  rcases lt_or_gt_of_ne h.1 with hl|hl
  · have hx : (k:ℝ)+1 ≤ ⌊z⌋ := by exact_mod_cast (show k+1 ≤ ⌊z⌋ by omega)
    exact le_trans (by linarith [Int.floor_le z] : 1 ≤ z-k) (le_abs_self _)
  have hx : (⌊z⌋:ℝ)+2 ≤ k := by exact_mod_cast (show ⌊z⌋+2 ≤ k by omega)
  exact le_trans (by linarith [Int.lt_floor_add_one z] : 1 ≤ -(z-k)) (neg_le_abs _)

theorem unit (z : ℝ) {S : Finset ℤ} (h : pair z ⊆ S) :
    ∑ k ∈ S, chi (z-k)^2 = 1 := by
  rw [← sum_subset h (fun k _ hk => by simp [outside_pair z hk])]
  have ha := Int.floor_le z
  have hb := Int.lt_floor_add_one z
  rw [pair,sum_insert (by simp),sum_singleton,Int.cast_add,Int.cast_one,
    chi_small (show |z-(⌊z⌋:ℝ)| ≤ 1 by rw [abs_le]; constructor <;> linarith),
    chi_small (show |z-((⌊z⌋:ℝ)+1)| ≤ 1 by rw [abs_le]; constructor <;> linarith)]
  rw [show π/2 * (z-((⌊z⌋:ℝ)+1)) = π/2*(z-(⌊z⌋:ℝ))-π/2 by ring,
    cos_sub_pi_div_two,cos_sq_add_sin_sq]

theorem chi_dist (x y : ℝ) {S : Finset ℤ} (hx : pair x ⊆ S) (hy : pair y ⊆ S) :
    (∑ k ∈ S, (chi (x-k) - chi (y-k))^2) ≤ π^2*(x-y)^2 := by
  have hh : pair x ∪ pair y ⊆ S := union_subset hx hy
  rw [← sum_subset hh (fun k _ hk => by
    rw [mem_union,not_or] at hk
    simp [outside_pair x hk.1,outside_pair y hk.2])]
  refine (sum_le_sum (g:= fun _ => (π/2 * |x-y|)^2) (fun k _ => ?_)).trans ?_
  · have h := chi_lip (x-k) (y-k)
    rw [sub_sub_sub_cancel_right] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sum_const,nsmul_eq_mul]
  have h4 : (pair x ∪ pair y).card ≤ 4 :=
    (card_union_le _ _).trans (by rw [pair_card,pair_card])
  exact (mul_le_mul_of_nonneg_right (show ((pair x ∪ pair y).card:ℝ) ≤ 4 by exact_mod_cast h4)
    (sq_nonneg _)).trans_eq (by rw [mul_pow,sq_abs]; ring)

def index (W x : ℝ) := log |x| / W
def coeff (W x : ℝ) (k : ℤ) := chi (index W x - k)
def level (W : ℝ) (k : ℤ) := exp ((k-1)*W)
def penalty (W : ℝ) := π^2 / W^2

theorem level_bound {W x : ℝ} {k : ℤ} (hw : 0 < W) (hx : x ≠ 0) (hc : coeff W x k ≠ 0) :
    level W k ^ 2 ≤ x^2 ∧ x^2 ≤ exp (4*W) * level W k ^ 2 := by
  have ha : |index W x - k| < 1 := lt_of_not_ge (fun h => hc (chi_zero h))
  rw [abs_lt,index] at ha
  have hl : exp (((k:ℝ)-1)*W) ≤ |x| :=
    (le_log_iff_exp_le (abs_pos.mpr hx)).mp ((le_div_iff₀ hw).mp (by linarith))
  have hu : |x| ≤ exp (((k:ℝ)+1)*W) :=
    (log_le_iff_le_exp (abs_pos.mpr hx)).mp ((div_le_iff₀ hw).mp (by linarith))
  refine ⟨by simpa only [level,sq_abs] using pow_le_pow_left₀ (exp_pos _).le hl 2,?_⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq (by
    simp only [level,sq,← exp_add]; congr 1; ring)

theorem coeff_cost (W x y : ℝ) {S : Finset ℤ}
    (hx : pair (index W x) ⊆ S) (hy : pair (index W y) ⊆ S) :
    |x*y| * (∑ k ∈ S, (coeff W x k - coeff W y k)^2) ≤ penalty W * (x-y)^2 := by
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  by_cases hx' : x = 0
  · rw [hx',zero_mul,abs_zero,zero_mul]; positivity
  by_cases hy' : y = 0
  · rw [hy',mul_zero,abs_zero,zero_mul]; positivity
  refine (mul_le_mul_of_nonneg_left (chi_dist _ _ hx hy) (abs_nonneg (x*y))).trans ?_
  rw [index,index,← sub_div,div_pow,abs_mul]
  have he := (log_sq (abs_pos.mpr hx') (abs_pos.mpr hy')).trans
    (show (|x|-|y|)^2 ≤ (x-y)^2 by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le x y) 2)
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left he hp)
  unfold penalty
  ring
end
end Transition.Amp
#print axioms Transition.Amp.coeff_cost
#print axioms Transition.Amp.level_bound
#print axioms Transition.Amp.unit
