import P8Hardcore.Model
namespace Transition.Green
open P8Hardcore
noncomputable section
open Classical
set_option maxHeartbeats 850000

-- Adapt the two free block equivalences and weight identity from
-- p8_hardcore/P8Hardcore/ConditionalBlocks.lean.
variable {V : Type*} (G : SimpleGraph V)

/-- Legal configurations confined to a specified set of vertices. -/
abbrev BlockState (B : Finset V) := {Y : State G // Y.val ⊆ B}

/-- A state extending the fixed exterior, with all other occupied sites in the block. -/
abbrev BlockFiber (E : State G) (B : Finset V) :=
  {X : State G // E.val ⊆ X.val ∧ X.val ⊆ E.val ∪ B}

/-- The induced graph on a block of vertices. -/
def blockGraph (B : Finset V) : SimpleGraph {a // a ∈ B} := G.comap Subtype.val

/-- The confined configurations are exactly the configurations of the
induced graph, with their vertex labels embedded in the ambient graph. -/
def blockStateEquiv (B : Finset V) : State (blockGraph G B) ≃ BlockState G B where
  toFun Y := ⟨⟨Y.val.map (Function.Embedding.subtype (· ∈ B)),
    (SimpleGraph.isIndepSet_iff G).mpr (by
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      exact (SimpleGraph.isIndepSet_iff _).mp Y.property hx hy
        (fun h => hab (congrArg Subtype.val h)))⟩, by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact x.property⟩
  invFun Y := ⟨Y.val.val.subtype (· ∈ B), (SimpleGraph.isIndepSet_iff _).mpr (by
    intro a ha b hb hab
    exact (SimpleGraph.isIndepSet_iff G).mp Y.val.property
      (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
      (fun h => hab (Subtype.ext h)))⟩
  left_inv Y := by
    apply Subtype.ext
    ext v
    simp only [Finset.mem_subtype, Finset.mem_map]
    exact ⟨fun ⟨w, hw, he⟩ => (Subtype.ext he : w = v) ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  right_inv Y := by
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.subtype_map_of_mem Y.property

theorem weight_blockStateEquiv (B : Finset V) (u : V → ℝ) (Y : State (blockGraph G B)) :
    weight G u (blockStateEquiv G B Y).val = weight (blockGraph G B) (u ∘ Subtype.val) Y := by
  exact Finset.prod_map Y.val (Function.Embedding.subtype (· ∈ B)) u

/-- Restrict a legal configuration to a vertex block. -/
def restrictBlock (X : State G) (B : Finset V) : BlockState G B :=
  ⟨⟨X.val ∩ B, X.property.mono (by intro a ha; exact (Finset.mem_inter.mp ha).1)⟩,
    Finset.inter_subset_right⟩

private theorem indep_union (X Y : State G)
    (hn : ∀ a ∈ X.val, ∀ b ∈ Y.val, ¬G.Adj a b) :
    G.IsIndepSet ((X.val ∪ Y.val : Finset V) : Set V) := by
  apply (SimpleGraph.isIndepSet_iff G).mpr
  intro a ha b hb hab
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact (SimpleGraph.isIndepSet_iff G).mp X.property ha hb hab
  · exact hn a ha b hb
  · exact fun h => hn b hb a ha h.symm
  · exact (SimpleGraph.isIndepSet_iff G).mp Y.property ha hb hab

variable (E : State G) (B C : Finset V)

/-- Combining two disjoint free blocks with the fixed exterior. Cross-block
nonadjacency guarantees that every combination is a legal state. -/
def combineBlocks
    (hEB : ∀ a ∈ E.val, ∀ b ∈ B ∪ C, ¬G.Adj a b)
    (hBC : ∀ a ∈ B, ∀ b ∈ C, ¬G.Adj a b)
    (Y : BlockState G B) (Z : BlockState G C) : BlockFiber G E (B ∪ C) := by
  let W : State G := ⟨Y.val.val ∪ Z.val.val,
    indep_union G Y.val Z.val (fun a ha b hb => hBC a (Y.property ha) b (Z.property hb))⟩
  let X : State G := ⟨E.val ∪ W.val, indep_union G E W (by
    intro a ha b hb
    apply hEB a ha b
    exact (Finset.mem_union.mp hb).elim
      (fun hy => Finset.mem_union_left _ (Y.property hy))
      (fun hz => Finset.mem_union_right _ (Z.property hz)))⟩
  exact ⟨X, Finset.subset_union_left, Finset.union_subset_union_right
    (Finset.union_subset_union Y.property Z.property)⟩

/-- Restriction to the two blocks inverts gluing with the exterior. -/
def blockFiberEquiv (hE : Disjoint E.val (B ∪ C)) (hD : Disjoint B C)
    (hEB : ∀ a ∈ E.val, ∀ b ∈ B ∪ C, ¬G.Adj a b)
    (hBC : ∀ a ∈ B, ∀ b ∈ C, ¬G.Adj a b) :
    BlockState G B × BlockState G C ≃ BlockFiber G E (B ∪ C) where
  toFun Y := combineBlocks G E B C hEB hBC Y.1 Y.2
  invFun X := (restrictBlock G X.val B, restrictBlock G X.val C)
  left_inv := by
    intro ⟨Y, Z⟩
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext <;> ext a
    · change a ∈ (E.val ∪ (Y.val.val ∪ Z.val.val)) ∩ B ↔ a ∈ Y.val.val
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨h, ha⟩ => ?_, fun hy => ⟨Or.inr (Or.inl hy), Y.property hy⟩⟩
      rcases h with he | hy | hz
      · exact (Finset.disjoint_left.mp hE he (Finset.mem_union_left _ ha)).elim
      · exact hy
      · exact (Finset.disjoint_left.mp hD ha (Z.property hz)).elim
    · change a ∈ (E.val ∪ (Y.val.val ∪ Z.val.val)) ∩ C ↔ a ∈ Z.val.val
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨h, ha⟩ => ?_, fun hz => ⟨Or.inr (Or.inr hz), Z.property hz⟩⟩
      rcases h with he | hy | hz
      · exact (Finset.disjoint_left.mp hE he (Finset.mem_union_right _ ha)).elim
      · exact (Finset.disjoint_left.mp hD (Y.property hy) ha).elim
      · exact hz
  right_inv X := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    change a ∈ E.val ∪ ((X.val.val ∩ B) ∪ (X.val.val ∩ C)) ↔ a ∈ X.val.val
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun h => ?_, fun ha => ?_⟩
    · rcases h with he | ⟨ha, _⟩ | ⟨ha, _⟩
      · exact X.property.1 he
      · exact ha
      · exact ha
    · rcases Finset.mem_union.mp (X.property.2 ha) with he | hbc
      · exact Or.inl he
      · exact Or.inr ((Finset.mem_union.mp hbc).imp (And.intro ha) (And.intro ha))

theorem weight_combineBlocks (hE : Disjoint E.val (B ∪ C)) (hD : Disjoint B C)
    (hEB : ∀ a ∈ E.val, ∀ b ∈ B ∪ C, ¬G.Adj a b)
    (hBC : ∀ a ∈ B, ∀ b ∈ C, ¬G.Adj a b)
    (u : V → ℝ) (Y : BlockState G B) (Z : BlockState G C) :
    weight G u (combineBlocks G E B C hEB hBC Y Z).val =
      weight G u E * (weight G u Y.val * weight G u Z.val) := by
  change (∏ a ∈ E.val ∪ (Y.val.val ∪ Z.val.val), u a) = _
  rw [Finset.prod_union (hE.mono_right (Finset.union_subset_union Y.property Z.property)),
    Finset.prod_union (hD.mono Y.property Z.property)]
  rfl

variable [Fintype V]


open Finset

structure Split : Prop where
  disjoint : Disjoint B C
  cover : B ∪ C = univ
  separate : ∀ i ∈ B, ∀ j ∈ C, ¬G.Adj i j

variable {G B C}
theorem Split.swap (s : Split G B C) : Split G C B :=
  ⟨s.disjoint.symm,by rw [union_comm,s.cover],fun i hi j hj ha => s.separate j hj i hi ha.symm⟩

def glueEquiv (s : Split G B C) :
    State (blockGraph G B) × State (blockGraph G C) ≃ State G :=
  (Equiv.prodCongr (blockStateEquiv G B) (blockStateEquiv G C)).trans
    ((blockFiberEquiv G (emptyState G) B C (Finset.disjoint_empty_left _) s.disjoint
      (by simp [emptyState]) s.separate).trans {
        toFun := fun X => X.val
        invFun := fun X => ⟨X,empty_subset _,by rw [s.cover];exact fun _ _ => mem_union_right _ (mem_univ _)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

def glue (s : Split G B C) (X : State (blockGraph G B)) (Y : State (blockGraph G C)) :=
  glueEquiv s (X,Y)

theorem glue_val (s : Split G B C) (X : State (blockGraph G B)) (Y : State (blockGraph G C)) :
    (glue s X Y).val = (blockStateEquiv G B X).val.val ∪ (blockStateEquiv G C Y).val.val := by
  change (∅ : Finset V) ∪ _ = _
  rw [empty_union]
  rfl

theorem glue_swap (s : Split G B C) (X : State (blockGraph G B)) (Y : State (blockGraph G C)) :
    glue s X Y = glue s.swap Y X := by
  apply Subtype.ext
  rw [glue_val,glue_val,union_comm]

theorem glue_weight (s : Split G B C) (u : V → ℝ)
    (X : State (blockGraph G B)) (Y : State (blockGraph G C)) :
    weight G u (glue s X Y) =
      weight (blockGraph G B) (u ∘ Subtype.val) X * weight (blockGraph G C) (u ∘ Subtype.val) Y := by
  rw [← weight_blockStateEquiv G B u X,← weight_blockStateEquiv G C u Y]
  unfold weight
  rw [glue_val,prod_union (s.disjoint.mono (blockStateEquiv G B X).property (blockStateEquiv G C Y).property)]

theorem glue_partition (s : Split G B C) (u : V → ℝ) :
    partition G u = partition (blockGraph G B) (u ∘ Subtype.val) *
      partition (blockGraph G C) (u ∘ Subtype.val) := by
  have hp (S : Finset V) : partition (blockGraph G S) (u ∘ Subtype.val) =
      ∑ X, weight (blockGraph G S) (u ∘ Subtype.val) X := by
    exact sum_congr (congrArg (fun I : Fintype (State (blockGraph G S)) => @Finset.univ _ I)
      (Subsingleton.elim _ _)) (fun _ _ => rfl)
  rw [hp,hp]
  refine ((glueEquiv s).sum_comp (weight G u)).symm.trans ?_
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun Y _ => glue_weight s u X Y

theorem glue_mean (s : Split G B C) (u : V → ℝ) (f : State G → ℝ) :
    mean (hardCore G u) f =
      mean (hardCore (blockGraph G B) (u ∘ Subtype.val)) (fun X =>
        mean (hardCore (blockGraph G C) (u ∘ Subtype.val)) (fun Y => f (glue s X Y))) := by
  refine ((glueEquiv s).sum_comp (fun Z => hardCore G u Z * f Z)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  unfold mean
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  change hardCore G u (glue s X Y) * f (glue s X Y) = _
  rw [hardCore,glue_partition s,glue_weight,hardCore,hardCore,← div_mul_div_comm]
  ring
end
end Transition.Green
#print axioms Transition.Green.glue_mean