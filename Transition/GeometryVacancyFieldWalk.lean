import Transition.GeometryVacancyFieldStarCover
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {w : V} {s : Fin n → Bool}

def walkCost (G : Graph n) (p : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => p
  | k+1 => fun i => walkCost G p k i+row G (walkCost G p k) i

theorem walk_nonneg (G : Graph n) (hp : ∀ i, 0 ≤ p i) (k : ℕ) (i : Fin n) :
    0 ≤ walkCost G p k i := by
  induction k generalizing i with
  | zero => exact hp i
  | succ k ih => exact add_nonneg (ih i) (sum_nonneg fun j _ => ih j)

theorem walk_total (hr : ∀ i, (G.neighborSet i).ncard = d) (p : Fin n → ℝ) (k : ℕ) :
    rateAvg (walkCost G p k) = (1+(d:ℝ))^k*rateAvg p := by
  induction k with
  | zero => simp [walkCost]
  | succ k ih =>
    rw [pow_succ',mul_assoc,← ih,rateAvg,rateAvg,walkCost,sum_add_distrib,row_total hr]
    ring

theorem walk_bound {proj : V → Fin n} (h : Covers N G proj) (hp : ∀ i, 0 ≤ p i)
    {k : ℕ} (hw : w ∈ Band.radius N k v) :
    p (proj w) ≤ walkCost G p k (proj v) := by
  induction k generalizing v with
  | zero =>
    simp only [Band.radius,mem_singleton] at hw
    rw [hw,walkCost]
  | succ k ih =>
    rw [walkCost]
    rw [Band.radius] at hw
    rcases mem_insert.mp hw with h'|h'
    · refine (ih ?_).trans (le_add_of_nonneg_right
        (sum_nonneg fun j _ => walk_nonneg G hp k j))
      rw [h']
      cases k <;> simp [Band.radius]
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h'
      exact (ih hj).trans ((single_le_sum (f:=walkCost G p k)
        (fun i _ => walk_nonneg G hp k i)
        (mem_filter.mpr ⟨mem_univ _,h.adj v j⟩ : proj (N v j) ∈ neighbors G (proj v))).trans
          (le_add_of_nonneg_left (walk_nonneg G hp k _)))

def cylinderError (N : V → Fin d → V) (w : V) (l q : ℝ) (R : ℕ)
    (s : ↑(supportStar N w R) → Bool) := |(starFrom N w l R s).1-q|

theorem walk_freq (c : RandomCover N v G s) (rev : ∀ i j, ∃ k, N (N i j) k = i)
    (hr : ∀ i, (G.neighborSet i).ncard = d) {k : ℕ} (hw : w ∈ Band.radius N k v)
    (l q : ℝ) (R : ℕ) :
    mean (c.freq (supportStar N w R)) (cylinderError N w l q R) ≤
    (1+(d:ℝ))^k*mean (c.freq (supportStar N v R)) (cylinderError N v l q R) := by
  letI := c.space
  letI := c.prob
  let u := fun i => |fieldMsg G s l R i-q|
  have he (f : Fin n → ℝ) : rateAvg f = ∫ z, f (c.proj z v) ∂c.law := by
    rw [← finite_integral c.law (fun z => c.proj z v) c.measurable f]
    simp only [mean,c.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [finite_integral c.law _ (c.cylinder _),finite_integral c.law _ (c.cylinder _)]
  refine le_trans ?_ (le_of_eq ((walk_total hr u k).trans ?_))
  · rw [he]
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · exact Eventually.of_forall (fun _ => abs_nonneg _)
    · have hm : Measurable (fun z => c.proj z v) :=
        measurable_to_countable' c.measurable
      exact (integrable_const (μ:=c.law) (∑ i, |walkCost G u k i|)).mono'
        ((measurable_of_finite (walkCost G u k)).comp hm).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]
          exact single_le_sum (f:=fun i => |walkCost G u k i|) (fun _ _ => abs_nonneg _) (mem_univ (c.proj z v)))
    · filter_upwards [c.cover] with z hz
      rw [cylinderError,star_read,msgStar,hz.root rev]
      exact walk_bound hz (p:=u) (fun _ => abs_nonneg _) hw
  · rw [he]
    congr 1
    apply integral_congr_ae
    filter_upwards [c.cover] with z hz
    rw [cylinderError,star_read,msgStar,hz.root rev]
    
end
end Transition.Field
#print axioms Transition.Field.walk_freq


