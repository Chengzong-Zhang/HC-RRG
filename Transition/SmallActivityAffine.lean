import Transition.SmallActivityTransfer
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)

theorem observation (μ f : State G → ℝ) (i : Fin n) {Y Z : State G}
    (hy : Y ∈ extFiber G B X) (hz : Z ∈ extFiber G B X)
    (h : i ∈ Y.val ↔ i ∈ Z.val) :
    condSq G μ f (B.erase i) Y = condSq G μ f (B.erase i) Z := by
  have he : Y.val \ B = Z.val \ B := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  have hh : Y.val \ B.erase i = Z.val \ B.erase i := by
    ext k
    by_cases e : k = i
    · simpa [e] using h
    · simpa [e] using (show k ∈ Y.val \ B ↔ k ∈ Z.val \ B by rw [he])
  simp only [condSq,extFiber,hh]

theorem affine_exists (μ f : State G → ℝ) (hμ : ∀ Y, 0 < μ Y) (i : Fin n) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ a+b ∧ (i ∉ freeSet G B X → b = 0) ∧
      ∀ Y ∈ extFiber G B X, i ∈ B →
        condSq G μ f (B.erase i) Y = a + b*spin G i (freePart G B Y) := by
  let F := fixedPart G B X
  let g := condSq G μ f (B.erase i)
  have hF : F ∈ extFiber G B X := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    ext k; simp [F,fixedPart]
  have hn (Y) : 0 ≤ g Y := cond_nonneg G μ hμ _ _ _
  have zero (Y : State G) (hy : Y ∈ extFiber G B X) (hi : i ∈ B) (h : i ∉ Y.val) :
      g Y = g F := observation G B X μ f i hy hF (by simp [h,F,fixedPart,hi])
  by_cases ha : i ∈ freeSet G B X
  · have hi := (mem_filter.mp ha).1
    have hv : Available G F i := (mem_filter.mp ha).2
    let Z := insertState G F i hv
    have hz : Z ∈ extFiber G B X := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      ext k
      have hmem : k ∈ Z.val ↔ k = i ∨ k ∈ F.val := by
        exact @Finset.mem_insert _ (fun a b => Classical.propDecidable (a=b)) _ _ _
      by_cases e : k = i
      · simp [e,hi]
      · simp [hmem,e,F,fixedPart]
    have hiz : i ∈ Z.val :=
      @Finset.mem_insert_self _ (fun a b => Classical.propDecidable (a=b)) _ _
    refine ⟨g F,g Z - g F,hn _,by linarith [hn Z],fun h => (h ha).elim,?_⟩
    intro Y hy _
    by_cases h : i ∈ Y.val
    · have he : g Y = g Z := observation G B X μ f i hy hz (by simp [h,hiz])
      change g Y = _
      simp [spin,freePart,h,hi,he]
    · change g Y = _
      simp [spin,freePart,h,zero Y hy hi h]
  · refine ⟨g F,0,hn _,by simpa using hn F,fun _ => rfl,?_⟩
    intro Y hy hi
    have h : i ∉ Y.val := fun hm => ha (free_subset G B X hy (mem_inter.mpr ⟨hm,hi⟩))
    change g Y = _
    simp [zero Y hy hi h]

theorem signal_affine {g : Fin n → State G → ℝ} {a b : Fin n → ℝ}
    (h : ∀ i, ∀ Y ∈ extFiber G B X, i ∈ B →
      g i Y = a i + b i * spin G i (freePart G B Y))
    (c m : ℝ) (Y : State G) (hy : Y ∈ extFiber G B X) :
    signal B g c m Y = (∑ i ∈ B, a i)/(c*m) +
      linear G (fun i => b i/(c*m)) (freePart G B Y) := by
  let Z := freePart G B Y
  have he : (∑ i ∈ B, b i * spin G i Z) = ∑ i ∈ Z.val, b i := by
    have hz : B.filter (fun i => i ∈ Z.val) = Z.val := by
      ext i; simp [Z,freePart]
    simp only [spin,mul_ite,mul_one,mul_zero,← sum_filter,hz]
  unfold signal
  rw [sum_congr rfl (fun i hi => h i Y hy hi),sum_add_distrib,he,add_div,linear,← sum_div]

end
end Transition.Local
#print axioms Transition.Local.affine_exists
