import Transition.RelaxedAnchorUniform
namespace Transition.Relaxed.Native31
open Finset Equiv Equiv.Perm
noncomputable section
open Classical
variable {n d k : ℕ} {p q : Pairing n d}

/-- Replace edges (x,q x),(y,q y) by (x,q y),(y,q x), keeping every other edge. -/
def Replace (q p : Pairing n d) :=
  ∃ x y : Stub n d, x ≠ y ∧ q.val x ≠ y ∧ p.val x = q.val y ∧ p.val y = q.val x ∧
    p.val (q.val x) = y ∧ p.val (q.val y) = x ∧
    ∀ i, i ≠ x → i ≠ y → i ≠ q.val x → i ≠ q.val y → p.val i = q.val i

inductive Steps (p : Pairing n d) : Pairing n d → ℕ → Prop
  | same : Steps p p 0
  | next (q r : Pairing n d) (k : ℕ) (hr : Steps p r k) (hq : Replace q r) : Steps p q (k+1)

theorem relabel_change (p : Pairing n d) (x y : Stub n d) :
    relabelFn (swap x y) p = p ∨ Replace (relabelFn (swap x y) p) p := by
  let q := relabelFn (swap x y) p
  have he (i : Stub n d) : q.val i = swap x y (p.val (swap x y i)) := rfl
  have ho (i : Stub n d) (hx : i ≠ x) (hy : i ≠ y)
      (hx' : i ≠ p.val x) (hy' : i ≠ p.val y) : p.val i = q.val i := by
    have ha : p.val i ≠ x := fun h => hx' (by rw [← h,p.property.1 i])
    have hb : p.val i ≠ y := fun h => hy' (by rw [← h,p.property.1 i])
    rw [he,swap_apply_of_ne_of_ne hx hy,swap_apply_of_ne_of_ne ha hb]
  by_cases h : x = y
  · subst y
    exact Or.inl (Subtype.ext (funext fun i => by change q.val i = _; rw [he]; simp))
  by_cases hm : p.val x = y
  · have h' : p.val y = x := by rw [← hm,p.property.1 x]
    left
    apply Subtype.ext
    funext i
    change q.val i = p.val i
    by_cases ha : i = x
    · rw [ha,he,swap_apply_left,h',swap_apply_left,hm]
    by_cases hb : i = y
    · rw [hb,he,swap_apply_right,hm,swap_apply_right,h']
    exact (ho i ha hb (by rwa [hm]) (by rwa [h'])).symm
  have hm' : p.val y ≠ x := fun h' => hm (by rw [← h',p.property.1 y])
  have hx : q.val x = p.val y := by
    rw [he,swap_apply_left,swap_apply_of_ne_of_ne hm' (p.property.2 _)]
  have hy : q.val y = p.val x := by
    rw [he,swap_apply_right,swap_apply_of_ne_of_ne (p.property.2 _) hm]
  right
  change Replace q p
  exact ⟨x,y,h,hx ▸ p.property.2 y,hy.symm,hx.symm,
    by rw [hx,p.property.1 y],by rw [hy,p.property.1 x],
    fun i hi hj h₁ h₂ => ho i hi hj (by rwa [← hy]) (by rwa [← hx])⟩

theorem steps_of (h : Reach (fun r => r = p) q k) :
    ∃ j ≤ k, Steps p q j := by
  induction h with
  | base r hr => exact ⟨0,le_rfl,hr.symm ▸ Steps.same⟩
  | step q k x y _ ih =>
    obtain ⟨j,hj,hh⟩ := ih
    rcases relabel_change q x y with he|he
    · exact ⟨j,by omega,he.symm ▸ hh⟩
    · exact ⟨j+1,by omega,.next _ _ _ hh he⟩
end
end Transition.Relaxed.Native31
