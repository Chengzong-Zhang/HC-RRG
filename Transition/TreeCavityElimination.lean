import Transition.TreeRootedPruning

/-! A rooted leaf elimination schedule and the exact product of field
corrections received by a surviving vertex. -/
namespace Transition.Local
noncomputable section
open Classical Finset

variable {V : Type} {G : SimpleGraph V}

inductive RootedLeafSchedule (ht : G.IsTree) (o : V) :
    Finset V → List (V × V) → Prop
  | nil : RootedLeafSchedule ht o {o} []
  | cons {S : Finset V} {i j : V} {tail : List (V × V)} :
      Leaf G S i j → i ≠ o → TreeLaw.depth ht o j < TreeLaw.depth ht o i →
      (∀ k ∈ S, TreeLaw.depth ht o k ≤ TreeLaw.depth ht o i) →
      RootedLeafSchedule ht o (S.erase i) tail →
      RootedLeafSchedule ht o S ((i,j)::tail)

theorem rooted_leaf_schedule (ht : G.IsTree) (S : Finset V) {o : V} (ho : o ∈ S) :
    ∃ steps, RootedLeafSchedule ht o S steps := by
  induction S using Finset.strongInductionOn
  next S ih =>
    by_cases h : S = {o}
    · subst S
      exact ⟨[],.nil⟩
    obtain ⟨i,j,hio,_,hdepth,hl,hmax⟩ := rooted_leaf_exists G ht S ho h
    obtain ⟨tail,htail⟩ := ih (S.erase i) (erase_ssubset hl.1) (mem_erase.mpr ⟨hio.symm,ho⟩)
    exact ⟨(i,j)::tail,.cons hl hio hdepth hmax htail⟩

def scheduleField : List (V × V) → (V → ℝ) → (V → ℝ)
  | [], u => u
  | (i,j)::tail, u => scheduleField tail (prune u i j)

/-- Multiply only the contributions whose updates reach the given vertex. -/
def scheduleFactors (k : V) : List (V × V) → (V → ℝ) → ℝ
  | [], _ => 1
  | (i,j)::tail, u =>
    (if k = j then 1+u i else 1) * scheduleFactors k tail (prune u i j)

theorem schedule_field_eq_div (steps : List (V × V)) (u : V → ℝ) {k : V}
    (hk : ∀ a ∈ steps, a.1 ≠ k) : scheduleField steps u k = u k / scheduleFactors k steps u := by
  induction steps generalizing u with
  | nil => simp [scheduleField,scheduleFactors]
  | cons a tail ih =>
    obtain ⟨i,j⟩ := a
    have hik : k ≠ i := (hk (i,j) (List.mem_cons_self ..)).symm
    have htail : ∀ a ∈ tail, a.1 ≠ k := fun a ha => hk a (List.mem_cons_of_mem _ ha)
    rw [scheduleField,scheduleFactors,ih (prune u i j) htail,prune,if_neg hik]
    split <;> simp [div_div]

theorem RootedLeafSchedule.prunes {ht : G.IsTree} {o : V} {S : Finset V}
    {steps : List (V × V)} (h : RootedLeafSchedule ht o S steps) (u : V → ℝ) :
    LeafPruning G S u {o} (scheduleField steps u) := by
  induction h generalizing u with
  | nil => exact .nil _ _
  | cons hl _ _ _ _ ih => exact .cons hl (ih _)

/-- Parent in the tree rooted at o, obtained from the unique path to o. -/
def cavityParent (ht : G.IsTree) (o i : V) : Option V :=
  if h : i = o then none else some (TreeLaw.leaf_side ht o i h).choose

theorem cavityParent_spec {ht : G.IsTree} {o i j : V} (h : cavityParent ht o i = some j) :
    G.Adj i j ∧ TreeLaw.depth ht o j < TreeLaw.depth ht o i := by
  unfold cavityParent at h
  split at h
  · contradiction
  · rename_i hio
    have he := Option.some.inj h
    subst j
    obtain ⟨ha,hd,_⟩ := (TreeLaw.leaf_side ht o i hio).choose_spec
    exact ⟨ha.symm,hd⟩

theorem RootedLeafSchedule.correct_parents {ht : G.IsTree} {o : V} {S : Finset V}
    {steps : List (V × V)} (h : RootedLeafSchedule ht o S steps)
    (hs : ∀ i ∈ S, ∀ j, cavityParent ht o i = some j → j ∈ S) :
    ∀ a ∈ steps, cavityParent ht o a.1 = some a.2 := by
  induction h with
  | nil => simp
  | @cons S i j tail hl hio _ hmax htail ih =>
    have hstep : cavityParent ht o i = some j := by
      let p := (TreeLaw.leaf_side ht o i hio).choose
      have hp : cavityParent ht o i = some p := dif_neg hio
      have hm := hs i hl.1 p hp
      have hpj := hl.2.2 p hm (cavityParent_spec hp).1
      exact hp.trans (congrArg some hpj)
    have hrest : ∀ k ∈ S.erase i, ∀ p, cavityParent ht o k = some p → p ∈ S.erase i := by
      intro k hk p hp
      have hkS := (mem_erase.mp hk).2
      refine mem_erase.mpr ⟨?_,hs k hkS p hp⟩
      intro e
      have hlt := (cavityParent_spec hp).2
      rw [e] at hlt
      exact (not_lt_of_ge (hmax k hkS)) hlt
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hstep
    · exact ih hrest a ha

theorem RootedLeafSchedule.mem_sources {ht : G.IsTree} {o k : V} {S : Finset V}
    {steps : List (V × V)} (h : RootedLeafSchedule ht o S steps) :
    k ∈ S ↔ k = o ∨ k ∈ steps.map Prod.fst := by
  induction h with
  | nil => simp
  | @cons S i j tail hl hio _ _ _ ih =>
    by_cases hki : k = i
    · subst k
      exact iff_of_true hl.1 (by simp)
    · rw [← show k ∈ S.erase i ↔ k ∈ S from by simp [hki],ih]
      simp [hki]

theorem RootedLeafSchedule.distinct_sources {ht : G.IsTree} {o : V} {S : Finset V}
    {steps : List (V × V)} (h : RootedLeafSchedule ht o S steps) :
    (steps.map Prod.fst).Nodup := by
  induction h with
  | nil => simp
  | @cons S i j tail _ _ _ _ htail ih =>
    simp only [List.map_cons,List.nodup_cons]
    exact ⟨fun hi => not_mem_erase i S (htail.mem_sources.mpr (Or.inr hi)),ih⟩

/-- The activity at a vertex when it is removed, with the last activity
at the root. A previously removed site's value is retained by its update. -/
def scheduleOdds : List (V × V) → (V → ℝ) → (V → ℝ)
  | [], u => u
  | (i,j)::tail, u => Function.update (scheduleOdds tail (prune u i j)) i (u i)

theorem scheduleOdds_nonneg (steps : List (V × V)) (u : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (i : V) : 0 ≤ scheduleOdds steps u i := by
  induction steps generalizing u with
  | nil => exact hu i
  | cons a tail ih =>
    obtain ⟨k,j⟩ := a
    by_cases h : i = k
    · subst k
      simpa [scheduleOdds] using hu i
    · simpa [scheduleOdds,Function.update_of_ne h] using ih (prune u k j) (prune_nonneg u k j hu)

/-- Every activity at elimination satisfies the exact child-product
recursion. The statement also applies to a partially pruned tree. -/
theorem RootedLeafSchedule.odds_eq {ht : G.IsTree} {o : V} {S : Finset V}
    {steps : List (V × V)} (h : RootedLeafSchedule ht o S steps) (u : V → ℝ)
    (hs : ∀ i ∈ S, ∀ j, cavityParent ht o i = some j → j ∈ S) :
    ∀ k ∈ S, scheduleOdds steps u k = u k /
      ∏ l ∈ S.filter (fun l => cavityParent ht o l = some k), (1+scheduleOdds steps u l) := by
  induction h generalizing u with
  | nil =>
    intro k hk
    rw [mem_singleton.mp hk]
    have hparent : cavityParent ht o o = none := dif_pos rfl
    simp [scheduleOdds,filter_singleton,hparent]
  | @cons S i j tail hl hio hdepth hmax htail ih =>
    let v := prune u i j
    have hstep := (RootedLeafSchedule.cons hl hio hdepth hmax htail).correct_parents hs
      (i,j) (List.mem_cons_self ..)
    have hrest : ∀ k ∈ S.erase i, ∀ p, cavityParent ht o k = some p → p ∈ S.erase i := by
      intro k hk p hp
      have hkS := (mem_erase.mp hk).2
      refine mem_erase.mpr ⟨?_,hs k hkS p hp⟩
      intro hpi
      have hlt := (cavityParent_spec hp).2
      rw [hpi] at hlt
      exact (not_lt_of_ge (hmax k hkS)) hlt
    intro k hk
    by_cases hki : k = i
    · subst k
      have hnone : S.filter (fun l => cavityParent ht o l = some i) = ∅ := by
        ext l
        constructor
        · intro hmem
          obtain ⟨hlS,hlp⟩ := mem_filter.mp hmem
          exact ((not_lt_of_ge (hmax l hlS)) (cavityParent_spec hlp).2).elim
        · intro hmem
          simp at hmem
      simp [scheduleOdds,hnone]
    · have hremaining (l : V) (hle : l ∈ S.erase i) :
          scheduleOdds ((i,j)::tail) u l = scheduleOdds tail v l := by
        simp [scheduleOdds,Function.update_of_ne (mem_erase.mp hle).1,v]
      have hprod :
          (∏ l ∈ S.filter (fun l => cavityParent ht o l = some k),
            (1+scheduleOdds ((i,j)::tail) u l)) =
            (if k = j then 1+u i else 1) *
              ∏ l ∈ (S.erase i).filter (fun l => cavityParent ht o l = some k),
                (1+scheduleOdds tail v l) := by
        have htailprod :
            (∏ l ∈ (S.erase i).filter (fun l => cavityParent ht o l = some k),
              (1+scheduleOdds ((i,j)::tail) u l)) =
              (∏ l ∈ (S.erase i).filter (fun l => cavityParent ht o l = some k),
                (1+scheduleOdds tail v l)) := by
          exact prod_congr rfl fun l hmem => congrArg (1 + ·) (hremaining l (mem_filter.mp hmem).1)
        have hset : (insert i (S.erase i)).filter (fun l => cavityParent ht o l = some k) =
            S.filter (fun l => cavityParent ht o l = some k) := by rw [insert_erase hl.1]
        rw [← hset,filter_insert]
        change cavityParent ht o i = some j at hstep
        by_cases hkj : k = j
        · subst k
          rw [if_pos hstep,if_pos rfl,prod_insert,htailprod]
          · simp [scheduleOdds]
          · intro hi
            exact not_mem_erase i S (mem_filter.mp hi).1
        · rw [if_neg (fun hp => hkj (Option.some.inj (hp.symm.trans hstep))),
            if_neg hkj,one_mul,htailprod]
      rw [hremaining k (mem_erase.mpr ⟨hki,hk⟩), ih v hrest k (mem_erase.mpr ⟨hki,hk⟩),
        hprod]
      by_cases hkj : k = j
      · have hji : j ≠ i := fun e => hki (hkj.trans e)
        simp [v,prune,hkj,hji,div_div]
      · simp [v,prune,hki,hkj]

end
end Transition.Local

#print axioms Transition.Local.rooted_leaf_schedule
#print axioms Transition.Local.schedule_field_eq_div
#print axioms Transition.Local.RootedLeafSchedule.prunes
#print axioms Transition.Local.RootedLeafSchedule.correct_parents
#print axioms Transition.Local.RootedLeafSchedule.distinct_sources
#print axioms Transition.Local.RootedLeafSchedule.odds_eq
