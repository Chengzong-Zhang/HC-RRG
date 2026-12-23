import Transition.RelaxedLemma

namespace Transition.Relaxed
open P8Hardcore Finset Transition.ExitPath
noncomputable section
open Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (S : State G)

def inside (j : ℕ) (Y : State (graph G S)) := (Y.val \ S.val).card ≤ j
def shell (j : ℕ) (Y : State (graph G S)) := (Y.val \ S.val).card = j
def retain (j : ℕ) (X : State G) (Y : State (graph G S)) :=
  inside G S j Y ∧ X.val \ S.val ⊆ Y.val

theorem inside_increasing (j : ℕ) : Increasing G S true (inside G S j) := by
  intro X Y h hy
  refine le_trans (card_le_card ?_) (show (Y.val \ S.val).card ≤ j from hy)
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨h.2 i ⟨hb,Or.inl rfl⟩ ha,hb⟩

theorem inside_boundary {u : V → ℝ} (hu : ∀ i, 0 < u i) (j : ℕ) :
    Boundary (bath (graph G S) u) (inside G S j) (shell G S j) := by
  intro X Y hx hy hp
  obtain ⟨i,hi⟩ := LiteralExit.erasure _ _ hu X Y (fun e => hy (e ▸ hx)) hp
  have h : Y.val \ S.val ⊆ insert i (X.val \ S.val) := by
    intro k hk
    obtain ⟨hy',hs⟩ := mem_sdiff.mp hk
    by_cases he : k = i
    · exact mem_insert.mpr (Or.inl he)
    have hk' : k ∈ Y.val.erase i := mem_erase.mpr ⟨he,hy'⟩
    rw [← hi] at hk'
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨mem_of_mem_erase hk',hs⟩))
  have hh := (card_le_card h).trans (card_insert_le _ _)
  unfold inside at hx hy
  unfold shell
  omega

def raw (u : V → ℝ) (E : State (graph G S) → Prop) :=
  ∑ Y : State (graph G S) with E Y, weight (graph G S) u Y

theorem mass_eq_raw (u : V → ℝ) (E : State (graph G S) → Prop) :
    mass (hardCore (graph G S) u) E = raw G S u E / partition (graph G S) u := by
  rw [mass,raw,sum_div,sum_filter]
  rfl

theorem weighted_injection {A B : Type*} [Fintype A] [Fintype B] {E : B → Prop}
    (f : A → B) (hf : Function.Injective f) (he : ∀ a, E (f a))
    (w : B → ℝ) (hw : ∀ y, 0 ≤ w y) :
    (∑ a, w (f a)) ≤ ∑ y with E y, w y := by
  rw [← sum_image (f:=w) hf.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hw y)
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,he a⟩

/-- Subsets of S extended by all the additional occupied sites in X. -/
def fill (X : State G) (hs : S.val ⊆ X.val) (T : ↥S.val.powerset) : State (graph G S) :=
  ⟨T.val ∪ (X.val \ S.val), (embed G S X).property.mono (by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact hs (mem_powerset.mp T.property h)
    · exact (mem_sdiff.mp h).1)⟩

theorem fill_inj (X : State G) (hs : S.val ⊆ X.val) :
    Function.Injective (fill G S X hs) := by
  have h (T : ↥S.val.powerset) : (fill G S X hs T).val ∩ S.val = T.val := by
    ext i
    simp only [fill,mem_inter,mem_union,mem_sdiff]
    exact ⟨fun h => h.1.resolve_right (fun e => e.2 h.2),
      fun hi => ⟨Or.inl hi,mem_powerset.mp T.property hi⟩⟩
  intro T U he
  exact Subtype.ext ((h T).symm.trans (by rw [he,h]))

theorem retain_lower {u : V → ℝ} (hu : ∀ i, 0 < u i) (j : ℕ)
    (X : State G) (hs : S.val ⊆ X.val) (hj : (X.val \ S.val).card ≤ j) :
    (∏ i ∈ S.val, (1 + u i)) * (∏ i ∈ X.val \ S.val, u i) ≤
      raw G S u (retain G S j X) := by
  have h (T : ↥S.val.powerset) : retain G S j X (fill G S X hs T) := by
    refine ⟨le_trans (card_le_card ?_) hj,subset_union_right⟩
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    exact (mem_union.mp ha).resolve_left (fun e => hb (mem_powerset.mp T.property e))
  refine le_trans ?_ (weighted_injection (fill G S X hs) (fill_inj G S X hs) h
    (weight (graph G S) u) (fun y => prod_nonneg fun i _ => (hu i).le))
  rw [prod_one_add,← sum_attach,sum_mul]
  refine le_of_eq (sum_congr rfl fun T _ => ?_)
  exact (prod_union (disjoint_left.mpr (fun i hi hi' =>
    (mem_sdiff.mp hi').2 (mem_powerset.mp T.property hi)))).symm
end
end Transition.Relaxed
