import P8Hardcore.PairingSimplicity

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*}

def forcePair (p : Pairing A) (a c : A) (hac : a ≠ c) : Pairing A :=
  (partnerEquiv a c hac p).2.val

theorem forcePair_apply (p : Pairing A) (a c : A) (hac : a ≠ c) (x : A) :
    (forcePair p a c hac).val x =
      Equiv.swap c (p.val a) (p.val (Equiv.swap c (p.val a) x)) := by
  change (relabel (Equiv.swap c (p.val a)) p).val x = _
  rw [relabel_apply, Equiv.symm_swap]

theorem forcePair_at_left (p : Pairing A) (a c : A) (hac : a ≠ c) :
    (forcePair p a c hac).val a = c :=
  (partnerEquiv a c hac p).2.property

theorem forcePair_at_right (p : Pairing A) (a c : A) (hac : a ≠ c) :
    (forcePair p a c hac).val c = a := by
  let q := forcePair p a c hac
  change q.val c = a
  rw [← forcePair_at_left p a c hac, q.property.1]

theorem forcePair_undo (p : Pairing A) (a c : A) (hac : a ≠ c) :
    forcePair (forcePair p a c hac) a (p.val a) (p.property.2 a).symm = p := by
  change relabel (Equiv.swap (p.val a) ((forcePair p a c hac).val a))
    (relabel (Equiv.swap c (p.val a)) p) = p
  rw [forcePair_at_left, Equiv.swap_comm (p.val a) c, ← Equiv.symm_swap]
  exact relabel_symm _ p

theorem forcePair_at_old_left_partner (p : Pairing A) (a c : A) (hac : a ≠ c) :
    (forcePair p a c hac).val (p.val a) = p.val c := by
  have hdc : p.val c ≠ c := p.property.2 c
  have hdb : p.val c ≠ p.val a := fun he => hac (p.val.injective he).symm
  rw [forcePair_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdc hdb]

theorem forcePair_at_old_right_partner (p : Pairing A) (a c : A) (hac : a ≠ c) :
    (forcePair p a c hac).val (p.val c) = p.val a := by
  let q := forcePair p a c hac
  change q.val (p.val c) = p.val a
  rw [← forcePair_at_old_left_partner p a c hac, q.property.1]

theorem forcePair_off (p : Pairing A) (a c : A) (hac : a ≠ c) {x : A}
    (ha : x ≠ a) (hb : x ≠ p.val a) (hc : x ≠ c) (hd : x ≠ p.val c) :
    (forcePair p a c hac).val x = p.val x := by
  have hpc : p.val x ≠ c := fun h => hd (p.val.injective (h.trans (p.property.1 c).symm))
  have hpb : p.val x ≠ p.val a := fun h => ha (p.val.injective h)
  rw [forcePair_apply, Equiv.swap_apply_of_ne_of_ne hc hb, Equiv.swap_apply_of_ne_of_ne hpc hpb]

variable {n d : ℕ}

def closedNeighborVertices (p : Pairing (HalfEdge n d)) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.image fun j : Fin d => (p.val (i, j)).1)

theorem card_closedNeighborVertices_le (p : Pairing (HalfEdge n d)) (i : Fin n) :
    (closedNeighborVertices p i).card ≤ d + 1 := by
  unfold closedNeighborVertices
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => (p.val (i, j)).1))

theorem mem_closedNeighborVertices (p : Pairing (HalfEdge n d)) (i j : Fin n) :
    j ∈ closedNeighborVertices p i ↔ j = i ∨ ∃ x : HalfEdge n d, x.1 = i ∧ (p.val x).1 = j := by
  simp only [closedNeighborVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  apply or_congr_right
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(i, a), rfl, ha⟩
  · rintro ⟨⟨v, a⟩, hv, ha⟩
    change v = i at hv
    subst v
    exact ⟨a, ha⟩

def repairForbiddenVertices (p : Pairing (HalfEdge n d)) (a : HalfEdge n d) : Finset (Fin n) :=
  closedNeighborVertices p a.1 ∪ closedNeighborVertices p (p.val a).1

/-- A non-loop auxiliary pair with both ends outside the two closed
endpoint neighborhoods can be used for the repair. -/
def RepairAuxiliary (p : Pairing (HalfEdge n d)) (a c : HalfEdge n d) : Prop :=
  c.1 ∉ repairForbiddenVertices p a ∧ (p.val c).1 ∉ repairForbiddenVertices p a ∧
    c.1 ≠ (p.val c).1

theorem RepairAuxiliary.ne_left {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) : a ≠ c := by
  intro he
  apply h.1
  exact Finset.mem_union_left _ ((mem_closedNeighborVertices p _ _).mpr (Or.inl (congrArg Prod.fst he).symm))

theorem RepairAuxiliary.ne_partner {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) : c ≠ p.val a := by
  intro he
  apply h.1
  exact Finset.mem_union_right _ ((mem_closedNeighborVertices p _ _).mpr (Or.inl (congrArg Prod.fst he)))

def repairPair (p : Pairing (HalfEdge n d)) (a c : HalfEdge n d)
    (h : RepairAuxiliary p a c) : Pairing (HalfEdge n d) := forcePair p a c h.ne_left

theorem RepairAuxiliary.vertex_ne {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) :
    c.1 ≠ a.1 ∧ c.1 ≠ (p.val a).1 ∧
    (p.val c).1 ≠ a.1 ∧ (p.val c).1 ≠ (p.val a).1 := by
  refine ⟨fun he => h.1 ?_, fun he => h.1 ?_, fun he => h.2.1 ?_, fun he => h.2.1 ?_⟩
  · exact Finset.mem_union_left _ ((mem_closedNeighborVertices p _ _).mpr (Or.inl he))
  · exact Finset.mem_union_right _ ((mem_closedNeighborVertices p _ _).mpr (Or.inl he))
  · exact Finset.mem_union_left _ ((mem_closedNeighborVertices p _ _).mpr (Or.inl he))
  · exact Finset.mem_union_right _ ((mem_closedNeighborVertices p _ _).mpr (Or.inl he))

private theorem old_near_ne_auxiliary {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) {x : HalfEdge n d}
    (hx : x.1 = a.1 ∨ x.1 = (p.val a).1) :
    (p.val x).1 ≠ c.1 ∧ (p.val x).1 ≠ (p.val c).1 := by
  have hh (v : Fin n) (hv : v ∉ repairForbiddenVertices p a) : (p.val x).1 ≠ v := by
    intro he
    rcases hx with hxa | hxb
    · exact hv (Finset.mem_union_left _ ((mem_closedNeighborVertices p _ _).mpr (Or.inr ⟨x, hxa, he⟩)))
    · exact hv (Finset.mem_union_right _ ((mem_closedNeighborVertices p _ _).mpr (Or.inr ⟨x, hxb, he⟩)))
  exact ⟨hh _ h.1, hh _ h.2.1⟩

private theorem repairPair_center_unique {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) (x : HalfEdge n d) :
    let q := repairPair p a c h
    (x.1 = a.1 → (q.val x).1 = (q.val a).1 → x = a) ∧
    (x.1 = (p.val a).1 → (q.val x).1 = (q.val (p.val a)).1 → x = p.val a) := by
  intro q
  have ha : q.val a = c := forcePair_at_left p a c h.ne_left
  have hb : q.val (p.val a) = p.val c := forcePair_at_old_left_partner p a c h.ne_left
  have hv := h.vertex_ne
  by_cases hxa : x = a
  · subst x
    rw [ha, hb]
    exact ⟨fun _ _ => rfl, fun _ he => (h.2.2 he).elim⟩
  by_cases hxb : x = p.val a
  · rw [hxb, ha, hb]
    exact ⟨fun _ he => (h.2.2 he.symm).elim, fun _ _ => rfl⟩
  by_cases hxc : x = c
  · subst x
    exact ⟨fun he => (hv.1 he).elim, fun he => (hv.2.1 he).elim⟩
  by_cases hxd : x = p.val c
  · rw [hxd]
    exact ⟨fun he => (hv.2.2.1 he).elim, fun he => (hv.2.2.2 he).elim⟩
  have hq : q.val x = p.val x := forcePair_off p a c h.ne_left hxa hxb hxc hxd
  rw [hq, ha, hb]
  exact ⟨fun hx he => ((old_near_ne_auxiliary h (Or.inl hx)).1 he).elim,
    fun hx he => ((old_near_ne_auxiliary h (Or.inr hx)).2 he).elim⟩

private theorem repairPair_new_edge_unique {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) {x y : HalfEdge n d} :
    let q := repairPair p a c h
    q.val x ≠ p.val x → y.1 = x.1 → (q.val y).1 = (q.val x).1 → y = x := by
  intro q hchanged hsource htarget
  have ha : q.val a = c := forcePair_at_left p a c h.ne_left
  have hb : q.val (p.val a) = p.val c := forcePair_at_old_left_partner p a c h.ne_left
  have hc : q.val c = a := forcePair_at_right p a c h.ne_left
  have hd : q.val (p.val c) = p.val a := forcePair_at_old_right_partner p a c h.ne_left
  by_cases hxa : x = a
  · subst x
    exact (repairPair_center_unique h y).1 hsource htarget
  by_cases hxb : x = p.val a
  · rw [hxb] at hsource htarget ⊢
    exact (repairPair_center_unique h y).2 hsource htarget
  by_cases hxc : x = c
  · subst x
    have hy : q.val y = a := (repairPair_center_unique h (q.val y)).1
      (htarget.trans (congrArg Prod.fst hc)) ((congrArg Prod.fst (q.property.1 y)).trans
        (hsource.trans (congrArg Prod.fst ha).symm))
    exact q.val.injective (hy.trans hc.symm)
  by_cases hxd : x = p.val c
  · rw [hxd] at hsource htarget ⊢
    have hy : q.val y = p.val a := (repairPair_center_unique h (q.val y)).2
      (htarget.trans (congrArg Prod.fst hd)) ((congrArg Prod.fst (q.property.1 y)).trans
        (hsource.trans (congrArg Prod.fst hb).symm))
    exact q.val.injective (hy.trans hd.symm)
  exact (hchanged (forcePair_off p a c h.ne_left hxa hxb hxc hxd)).elim

theorem repairPair_loop_preserved {p : Pairing (HalfEdge n d)} {a c x : HalfEdge n d}
    (h : RepairAuxiliary p a c) :
    x.1 = ((repairPair p a c h).val x).1 → x.1 = (p.val x).1 := by
  let q := repairPair p a c h
  change x.1 = (q.val x).1 → _
  intro hx
  have hv := h.vertex_ne
  by_cases hxa : x = a
  · subst x
    exact (hv.1 ((congrArg Prod.fst (forcePair_at_left p a c h.ne_left)).symm.trans hx.symm)).elim
  by_cases hxb : x = p.val a
  · rw [hxb, show q.val (p.val a) = p.val c from forcePair_at_old_left_partner p a c h.ne_left] at hx
    exact (hv.2.2.2 hx.symm).elim
  by_cases hxc : x = c
  · subst x
    exact (hv.1 (hx.trans (congrArg Prod.fst (forcePair_at_right p a c h.ne_left)))).elim
  by_cases hxd : x = p.val c
  · rw [hxd, show q.val (p.val c) = p.val a from forcePair_at_old_right_partner p a c h.ne_left] at hx
    exact (hv.2.2.2 hx).elim
  exact hx.trans (congrArg Prod.fst (forcePair_off p a c h.ne_left hxa hxb hxc hxd))

theorem repairPair_parallel_preserved {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) (w : ParallelWitness n d) :
    IsParallelWitness (repairPair p a c h) w → IsParallelWitness p w := by
  obtain ⟨⟨i, j⟩, ⟨a₀, b₀⟩, ⟨c₀, e₀⟩⟩ := w
  rintro ⟨hij, hab, hce, hq₁, hq₂⟩
  let q := repairPair p a c h
  let x : HalfEdge n d := (i, a₀)
  let y : HalfEdge n d := (i, b₀)
  have hxy : x ≠ y := fun he => hab (congrArg Prod.snd he)
  have htarget : (q.val y).1 = (q.val x).1 :=
    (congrArg Prod.fst hq₂).trans (congrArg Prod.fst hq₁).symm
  have hx : q.val x = p.val x := by
    by_cases he : q.val x = p.val x
    · exact he
    · exact (hxy (repairPair_new_edge_unique (x := x) (y := y) h he rfl htarget).symm).elim
  have hy : q.val y = p.val y := by
    by_cases he : q.val y = p.val y
    · exact he
    · exact (hxy (repairPair_new_edge_unique (x := y) (y := x) h he rfl htarget.symm)).elim
  exact ⟨hij, hab, hce, hx.symm.trans hq₁, hy.symm.trans hq₂⟩

/-- A defective matched edge is a loop or belongs to a pair of parallel edges. -/
def DefectiveHalfEdge (p : Pairing (HalfEdge n d)) (a : HalfEdge n d) : Prop :=
  a.1 = (p.val a).1 ∨ ∃ x : HalfEdge n d,
    x ≠ a ∧ x.1 = a.1 ∧ (p.val x).1 = (p.val a).1

theorem exists_defectiveHalfEdge {p : Pairing (HalfEdge n d)} (hp : 0 < defectRank p) :
    ∃ a, DefectiveHalfEdge p a := by
  by_contra hn
  apply hp.ne'
  apply (defectRank_zero_iff p).mpr
  apply (exists_realization_iff_simple p).mpr
  constructor
  · intro i j h
    exact hn ⟨(i, j), Or.inl h.symm⟩
  · intro i j k h
    by_contra hne
    exact hn ⟨(i, j), Or.inr ⟨(i, k), fun he => hne (congrArg Prod.snd he).symm, rfl, h.symm⟩⟩

private theorem indicator_sum_drop {W : Type*} [Fintype W] (P Q : W → Prop) (S : Finset W)
    (hQP : ∀ x, Q x → P x) (hS : ∀ x ∈ S, P x ∧ ¬Q x) :
    (∑ x, if Q x then (1 : ℝ) else 0) + S.card ≤ ∑ x, if P x then (1 : ℝ) else 0 := by
  have hs : (S.card : ℝ) = ∑ x, if x ∈ S then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.filter_univ_mem]
  rw [hs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ S
  · simp only [if_pos hx, if_pos (hS x hx).1, if_neg (hS x hx).2, zero_add, le_refl]
  · rw [if_neg hx, add_zero]
    by_cases hq : Q x
    · rw [if_pos hq, if_pos (hQP x hq)]
    · rw [if_neg hq]
      split <;> norm_num

private theorem repairPair_loop_count_drop {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) (S : Finset (HalfEdge n d))
    (hs : ∀ x ∈ S, x.1 = (p.val x).1 ∧ x.1 ≠ ((repairPair p a c h).val x).1) :
    loopWitnessCount (repairPair p a c h) + S.card / 2 ≤ loopWitnessCount p := by
  have hh := indicator_sum_drop (fun x => x.1 = (p.val x).1)
    (fun x => x.1 = ((repairPair p a c h).val x).1) S (fun _ => repairPair_loop_preserved h) hs
  unfold loopWitnessCount totalWeight
  rw [← add_div]
  convert div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 2) using 3
  all_goals
    try (apply Finset.sum_congr rfl; intro x _)
    dsimp only
    split_ifs <;> rfl

private theorem repairPair_parallel_count_drop {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) (S : Finset (ParallelWitness n d))
    (hs : ∀ w ∈ S, IsParallelWitness p w ∧ ¬IsParallelWitness (repairPair p a c h) w) :
    parallelWitnessCount (repairPair p a c h) + S.card ≤ parallelWitnessCount p :=
  indicator_sum_drop _ _ S (repairPair_parallel_preserved h) hs

private theorem repairPair_parallel_disappears {p : Pairing (HalfEdge n d)} {a c x : HalfEdge n d}
    (h : RepairAuxiliary p a c) (hloop : a.1 ≠ (p.val a).1)
    (hxa : x ≠ a) (hxs : x.1 = a.1) (hxt : (p.val x).1 = (p.val a).1) :
    ∃ w, IsParallelWitness p w ∧ ¬IsParallelWitness (repairPair p a c h) w := by
  let b := p.val a
  let y := p.val x
  have h₁ : a.2 ≠ x.2 := fun he => hxa ((Prod.ext hxs.symm he).symm)
  have h₂ : b.2 ≠ y.2 := fun he => hxa ((p.val.injective (Prod.ext hxt.symm he)).symm)
  let w : ParallelWitness n d := ((a.1, b.1), (a.2, x.2), (b.2, y.2))
  refine ⟨w, ⟨hloop, h₁, h₂, rfl, ?_⟩, ?_⟩
  · have hf : (a.1, x.2) = x := Prod.ext hxs.symm rfl
    rw [hf]
    exact Prod.ext hxt rfl
  · intro hw
    have ha : (repairPair p a c h).val a = c := forcePair_at_left p a c h.ne_left
    have hb : (repairPair p a c h).val a = b := hw.2.2.2.1
    exact h.vertex_ne.2.1 (congrArg Prod.fst (ha.symm.trans hb))

theorem repairPair_defectRank_lt {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) (ha : DefectiveHalfEdge p a) :
    defectRank (repairPair p a c h) < defectRank p := by
  let q := repairPair p a c h
  have hdrop : loopWitnessCount q + parallelWitnessCount q + 1 ≤
      loopWitnessCount p + parallelWitnessCount p := by
    by_cases hloop : a.1 = (p.val a).1
    · have ha' : q.val a = c := forcePair_at_left p a c h.ne_left
      have hb' : q.val (p.val a) = p.val c := forcePair_at_old_left_partner p a c h.ne_left
      have hl := repairPair_loop_count_drop h ({a, p.val a} : Finset (HalfEdge n d)) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hloop, fun e => h.vertex_ne.1 ((congrArg Prod.fst ha').symm.trans e.symm)⟩
        · obtain rfl := Finset.mem_singleton.mp hx
          rw [p.property.1]
          exact ⟨hloop.symm, fun e => h.vertex_ne.2.2.2 ((congrArg Prod.fst hb').symm.trans e.symm)⟩)
      have hh := repairPair_parallel_count_drop h ∅ (by simp)
      rw [Finset.card_pair (p.property.2 a).symm] at hl
      simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hh
      linarith only [hl, hh]
    · obtain ⟨x, hxa, hxs, hxt⟩ := ha.resolve_left hloop
      obtain ⟨w, hp, hq⟩ := repairPair_parallel_disappears h hloop hxa hxs hxt
      have hh := repairPair_parallel_count_drop h {w} (by
        intro y hy
        rw [Finset.mem_singleton.mp hy]
        exact ⟨hp, hq⟩)
      have hl := repairPair_loop_count_drop h ∅ (by simp)
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero] at hl
      simp only [Finset.card_singleton, Nat.cast_one] at hh
      linarith only [hl, hh]
  change ⌈loopWitnessCount q + parallelWitnessCount q⌉₊ <
    ⌈loopWitnessCount p + parallelWitnessCount p⌉₊
  have hn : 0 ≤ loopWitnessCount q + parallelWitnessCount q := by
    unfold loopWitnessCount totalWeight parallelWitnessCount
    exact add_nonneg (div_nonneg (Finset.sum_nonneg fun x _ => by dsimp only; split <;> norm_num)
      (by norm_num)) (Finset.sum_nonneg fun w _ => by split <;> norm_num)
  have ht := Nat.ceil_le_ceil hdrop
  rw [Nat.ceil_add_one hn] at ht
  exact ht

theorem repairPair_reverseEnds {p : Pairing (HalfEdge n d)} {a c : HalfEdge n d}
    (h : RepairAuxiliary p a c) (ha : DefectiveHalfEdge p a) :
    (a, p.val a) ∈ reverseRepairEnds (repairPair p a c h) := by
  let q := repairPair p a c h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_closedNeighborVertices q _ _).mpr ?_⟩
  by_cases hloop : a.1 = (p.val a).1
  · exact Or.inl hloop.symm
  · obtain ⟨x, hxa, hxs, hxt⟩ := ha.resolve_left hloop
    have hxb : x ≠ p.val a := fun he => hloop (hxs.symm.trans (congrArg Prod.fst he))
    have hxc : x ≠ c := fun he => h.vertex_ne.1 ((congrArg Prod.fst he).symm.trans hxs)
    have hxd : x ≠ p.val c := fun he => h.vertex_ne.2.2.1 ((congrArg Prod.fst he).symm.trans hxs)
    exact Or.inr ⟨x, hxs, (congrArg Prod.fst (forcePair_off p a c h.ne_left hxa hxb hxc hxd)).trans hxt⟩

end
end P8Hardcore.Pairing
