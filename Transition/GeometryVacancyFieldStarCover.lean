import Transition.GeometryVacancyFieldStar
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {s : Fin n → Bool} {proj : V → Fin n}

theorem msg_theta (G : Graph n) (hl : 0 ≤ l) (s : Fin n → Bool) (k : ℕ) (i : Fin n) :
    0 ≤ fieldMsg G s l k i ∧ fieldMsg G s l k i ≤ l/(1+l) := by
  let f := fun j => 1-(if j = i then 0 else graphMsg G s l k j i)
  have hf (j) : 0 ≤ f j ∧ f j ≤ 1 := by
    have h := graph_unit (G:=G) hl s k j i
    unfold f
    split <;> constructor <;> linarith
  have h₁ : 0 ≤ l*∏ j ∈ neighbors G i, f j := mul_nonneg hl (prod_nonneg (fun j _ => (hf j).1))
  have h₂ : l*∏ j ∈ neighbors G i, f j ≤ l := mul_le_of_le_one_right hl
    (prod_le_one (fun j _ => (hf j).1) (fun j _ => (hf j).2))
  refine ⟨(graph_unit hl s (k+1) i i).1,?_⟩
  rw [fieldMsg,graphMsg]
  change (l*∏ j ∈ neighbors G i, f j)/(1+l*∏ j ∈ neighbors G i, f j) ≤ _
  rw [div_le_div_iff₀ (by linarith only [h₁]) (by positivity)]
  linarith only [h₂]

def graphPair (G : Graph n) (l q : ℝ) (p : Fin n → ℝ) (i : Fin n) :=
  (checkCost G l p i,repair G l q p i)

theorem pair_covered (h : Covers N G proj) (p : Fin n → ℝ) (v : V) :
    starPair l q (p (proj v),fun j => p (proj (N v j))) = graphPair G l q p (proj v) := by
  have ht : (∀ j, p (proj v)+p (proj (N v j)) < 0.9) ↔
      ∀ i, G.Adj (proj v) i → p (proj v)+p i < 0.9 := by
    refine ⟨fun hj i hi => ?_,fun hi j => hi _ (h.adj v j)⟩
    obtain ⟨j,rfl⟩ := h.onto v i hi
    exact hj j
  have hb : (∑ j, phi (p (proj v)) (p (proj (N v j)))) = branch G p (proj v) := by
    simpa only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,branch,neighbors]
      using h.sum v (fun i => phi (p (proj v)) (p i))
  simp only [starPair,starSound,starError,ht,hb,graphPair,checkCost,repair,SoundSite,
    mismatch,defect]
  split <;> rfl

theorem pair_mean (c : RandomCover N v G s) (rev : ∀ i j, ∃ k, N (N i j) k = i)
    (l q : ℝ) (k : ℕ) (F : ℝ × ℝ → ℝ) :
    mean (c.freq (supportStar N v k)) (F ∘ starPair l q ∘ starFrom N v l k) =
      rateAvg (F ∘ graphPair G l q (fieldMsg G s l k)) := by
  letI := c.space
  letI := c.prob
  have he (f : Fin n → ℝ) : rateAvg f = ∫ w, f (c.proj w v) ∂c.law := by
    rw [← finite_integral c.law (fun w => c.proj w v) c.measurable f]
    simp only [mean,c.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [he,finite_integral c.law _ (c.cylinder _)]
  apply integral_congr_ae
  filter_upwards [c.cover] with w hw
  simp only [Function.comp_apply,star_read,msgStar,hw.root rev,pair_covered hw]

end
end Transition.Field
#print axioms Transition.Field.pair_mean
