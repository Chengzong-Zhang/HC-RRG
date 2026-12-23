import Transition.SmallActivityTransfer
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n : ℕ} (G : Graph n) (A C : Finset (Fin n))

def Separated : Prop := Disjoint A C ∧ ∀ i ∈ A, ∀ j ∈ C, ¬ G.Adj i j

theorem separated_free (hs : Separated G A C) {X Y : State G}
    (he : X.val \ (A ∪ C) = Y.val \ (A ∪ C)) : freeSet G A X = freeSet G A Y := by
  have h {U V : State G} (h : U.val \ (A ∪ C) = V.val \ (A ∪ C)) :
      freeSet G A U ⊆ freeSet G A V := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨ha,(available_iff_neighbors _ _ _).mpr
      ⟨by simp [fixedPart,ha],?_⟩⟩
    intro j hj hadj
    have hc : j ∉ C := fun hc => hs.2 i ha j hc hadj
    have hj' : j ∈ V.val \ (A ∪ C) := mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
      fun h' => (mem_union.mp h').elim (mem_sdiff.mp hj).2 hc⟩
    rw [← h] at hj'
    exact ((available_iff_neighbors _ _ _).mp hb).2 j
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hj').1,(mem_sdiff.mp hj).2⟩) hadj
  exact Subset.antisymm (h he) (h he.symm)

theorem separated_erase (hs : Separated G A C) (X : State G)
    {Y : State G} (hy : Y ∈ extFiber G A X) :
    Y.val \ C = (freePart G A Y).val ∪ (X.val \ (A ∪ C)) := by
  have hd := disjoint_left.mp hs.1
  ext i
  by_cases ha : i ∈ A
  · simp [freePart,ha,hd ha]
  · have he : i ∈ X.val ↔ i ∈ Y.val := by
      simpa [ha] using (show i ∈ X.val \ A ↔ i ∈ Y.val \ A by rw [(mem_filter.mp hy).2])
    simp [freePart,ha,he]

def outerStep (μ f : State G → ℝ) (S : Finset (Fin n)) :=
  let T := univ.filter (fun Y : State G => Y.val \ C = S)
  (∑ Y ∈ T, μ Y*f Y) / (∑ Y ∈ T, μ Y)

theorem pair_formula (hs : Separated G A C) (u : Fin n → ℝ) (hu : ∀ k, 0 < u k)
    (f : State G → ℝ) (X : State G) :
    let μ := hardCore G u
    step (fiberK G μ A) (step (fiberK G μ C) f) X =
      mean (hardCore G (restricted G A X u))
        (fun Z => outerStep G C μ f (Z.val ∪ (X.val \ (A ∪ C)))) := by
  apply mean_restricted G A X u hu
  intro Y hy
  change mean (fiberK G (hardCore G u) C Y) f = _
  rw [fiber_mean]
  simp only [extFiber,separated_erase G A C hs X hy,outerStep]

theorem pair_conditional (hs : Separated G A C) (u : Fin n → ℝ) (hu : ∀ k, 0 < u k)
    (f : State G → ℝ) :
    let μ := hardCore G u
    step (fiberK G μ A) (step (fiberK G μ C) f) = step (fiberK G μ (A ∪ C)) f := by
  let μ := hardCore G u
  let K := fiberK G μ
  let g := step (K A) (step (K C) f)
  have hp (Y) : 0 < μ Y := hardCore_pos G u hu Y
  funext X
  have eq (Y) (hy : Y ∈ extFiber G (A ∪ C) X) : g Y = g X := by
    have he := (mem_filter.mp hy).2
    unfold g K μ
    have hY := pair_formula G A C hs u hu f Y
    have hX := pair_formula G A C hs u hu f X
    dsimp only at hY hX
    rw [hY,hX]
    have hr : restricted G A Y u = restricted G A X u := by
      funext k
      simp only [restricted,separated_free G A C hs he]
    simp only [hr,he]
  have hg : mean (K (A ∪ C) X) g = g X := by
    have he (Y) : K (A ∪ C) X Y * g Y = K (A ∪ C) X Y * g X := by
      by_cases h : Y ∈ extFiber G (A ∪ C) X
      · rw [eq Y h]
      · simp [K,fiberK,h]
    simp only [mean,he,← sum_mul,show ∑ Y, K (A ∪ C) X Y = 1 from
      (fiber_kernel G μ _ hp).2 X,one_mul]
  change g X = mean (K (A ∪ C) X) f
  rw [← hg]
  unfold g K
  rw [mean_step (fiber_kernel G μ A hp) (fiber_restrict G μ _ X subset_union_left),
    mean_step (fiber_kernel G μ C hp) (fiber_restrict G μ _ X subset_union_right)]
end
end Transition.Local
#print axioms Transition.Local.pair_conditional
