import Transition.GeometryVacancyFineHitRates
import Transition.GeometryVacancyFineHitGraph
import Transition.GeometryVacancyFineHitBias
import Transition.GeometryVacancyAll
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy EscapeMarks
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

open P8Hardcore

def weight (d : ℕ) (c : Palette d) := min 0.5002 (paintWeight d c)
theorem weights (c : Palette d) : 0 ≤ weight d c ∧ weight d c ≤ 0.5002 :=
  ⟨le_min (by norm_num) (paint_range c).1,min_le_left _ _⟩

def Grid (d : ℕ) (U : ℝ → ℝ → ℝ) (v δ : ℝ) (n : ℕ) (G : Graph n) :=
  gridControl (cap d 0.0004) none
    (fun H f => Control d H f none (weight d) (paintHit d) U v δ) G

theorem grid_whp (r : Large d) (U : ℝ → ℝ → ℝ)
    {u m z x : ℝ} (hu : Bounded U u A) (hm : u ≤ power d m)
    (hz : z ≤ m+x) (hx : -0.9991+m ≤ x) :
    WithHighProbabilityDegree d (Grid d U (power d z) (power d x)) := by
  have hd := r.pos
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hc,hc',_⟩ := r.cost
  have he : Bounded U (power d m) A := by
    intro r k h₁ h₂ h₃
    obtain ⟨ha,hb,hc⟩ := hu r k h₁ h₂ h₃
    exact ⟨ha,hb.trans hm,hc⟩
  have hM : 0 < power d m := rpow_pos_of_pos r.hp _
  have hδ : 0 < power d x := rpow_pos_of_pos r.hp _
  have hv : 0 ≤ power d z := rpow_nonneg r.hp.le _
  apply whp_support hd (paint_card r.hd) hc (by linarith) (r.cost_rate hz hx)
  intro n hn H hH f hf
  obtain ⟨h₀,h₁,h₂⟩ := outside_half hn hc' H hH
  refine (graph_control H f none hf (weight d) (paintHit d) U weights he hM hv hδ).trans
    (slot_risk h₂ _ _ ?_)
  rw [show -((power d x)^2/(8*(power d z+power d m*power d x)))*n =
      -(n/2:ℝ)*(power d x)^2/(4*(power d z+power d m*power d x)) by field_simp; ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg h₁)
    (sq_nonneg _)) (by positivity)

def M₀ (d : ℕ) := power d (-0.247)
def Event (d n : ℕ) (G : Graph n) :=
  Grid d (mean (M₀ d)) (power d (-1.496)) (power d (-1.244)) n G ∧
  Grid d (test (M₀ d) (20*L d)) (power d (-1.496)) (power d (-1.244)) n G ∧
  Grid d (square (M₀ d)) (power d (-1.992)) (power d (-1.493)) n G

theorem linear (r : Large d) : 20*L d ≤ power d 0.001 := by
  have h := r.grow (by decide : 1 ≤ 22) (le_of_lt (by norm_num : (0.0001:ℝ)<0.001))
  rw [pow_one] at h
  linarith only [h,r.hl]

theorem event_whp (r : Large d) : WithHighProbabilityDegree d (Event d) := by
  have hM : 0 < M₀ d := rpow_pos_of_pos r.hp _
  have he : M₀ d*(20*L d) ≤ power d (-0.246) := by
    refine (mul_le_mul_of_nonneg_left (linear r) hM.le).trans_eq ?_
    unfold M₀ power
    rw [← rpow_add r.hp,show (-0.247+0.001:ℝ) = -0.246 by norm_num]
  have hs : (M₀ d)^2 = power d (-0.494) := by
    unfold M₀ power
    rw [sq,← rpow_add r.hp,show (-0.247+-0.247:ℝ) = -0.494 by norm_num]
  unfold Event
  apply joint_event
  · exact grid_whp r _ (mean_bounds hM) (m:=-0.247) le_rfl (by norm_num) (by norm_num)
  apply joint_event
  · exact grid_whp r _ (test_bounds hM (by linarith [r.hl])) he (by norm_num) (by norm_num)
  exact grid_whp r _ (square_bounds hM) hs.le (by norm_num) (by norm_num)

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.event_whp

