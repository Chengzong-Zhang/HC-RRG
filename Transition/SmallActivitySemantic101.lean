import Transition.SmallActivityPart
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}
variable (G : Graph n) (W : Finset (Fin n))

def edges (p : Fin n → Fin n → Prop) := (W ×ˢ W).filter (fun x =>
  G.Adj x.1 x.2 ∧ x.1 < x.2 ∧ p x.1 x.2)

theorem edge_count (p : Fin n → Fin n → Prop) (hp : ∀ i j, p i j ↔ p j i) :
    2 * ((edges G W p).card:ℝ) =
      ∑ i ∈ W, ∑ j ∈ N G W i, if p i j then (1:ℝ) else 0 := by
  let f (i j : Fin n) := if G.Adj i j ∧ i < j ∧ p i j then (1:ℝ) else 0
  have he : ((edges G W p).card:ℝ) = ∑ i ∈ W, ∑ j ∈ W, f i j := by
    unfold edges
    rw [← sum_boole,sum_product]
  rw [two_mul,he]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,N,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases ha : G.Adj i j
  · rcases lt_or_gt_of_ne ha.ne with hl | hl <;>
      simp [f,ha,ha.symm,hl,not_lt.mpr hl.le,hp j i]
  simp [f,ha,mt SimpleGraph.Adj.symm ha]

theorem edge_total :
    2 * ((edges G W fun _ _ => True).card:ℝ) = totalDeg G W := by
  rw [edge_count G W _ (fun _ _ => Iff.rfl)]
  simp [totalDeg,deg]

theorem block_self (L : Fin n → Fin n) {i : Fin n} (hi : i ∈ W) : i ∈ block W L i :=
  (block_mem _ _ _ _).mpr ⟨hi,hi,rfl⟩

theorem block_same (L : Fin n → Fin n) {i j : Fin n} (hi : i ∈ W) (hj : j ∈ W) :
    block W L i = block W L j ↔ L i = L j := by
  constructor
  · intro he
    have hh := block_self W L hi
    rw [he] at hh
    exact ((block_mem _ _ _ _).mp hh).2.2
  intro he
  simp [block,hi,hj,he]

theorem edge_cut (L : Fin n → Fin n) :
    2 * ((edges G W (fun i j => block W L i ≠ block W L j)).card:ℝ) = cut G W L := by
  rw [edge_count G W _ (fun _ _ => ne_comm)]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [ne_eq,block_same W L hi (mem_filter.mp hj).1]
end
end Transition.Part

namespace Transition
open P8Hardcore Part Finset
noncomputable section
open Classical

/-- Every seed gives complete blocks, with equality of blocks on each fiber.
The edge sets use the smaller endpoint first, hence count each edge once. -/
def Lemma101Semantic : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ ζ : ℝ, 0 < ζ → ∃ (η : ℝ) (r : ℕ), 0 < η ∧
  ∀ n (G : Graph n), (∀ i, (univ.filter (G.Adj i)).card ≤ d) →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (B : Ω → Finset (Fin n) → Fin n → Finset (Fin n)),
      (∀ s W i, (i ∉ W → B s W i = ∅) ∧ (i ∈ W → i ∈ B s W i) ∧
        ∀ j ∈ B s W i, j ∈ W ∧ B s W j = B s W i ∧
          ∃ p : G.Walk i j, p.length ≤ r) ∧
      (∀ s W Z i, (∀ j (p : G.Walk i j), p.length ≤ r → (j ∈ W ↔ j ∈ Z)) →
        (i ∈ W ↔ i ∈ Z) ∧ B s W i = B s Z i) ∧
      ∀ W, (∀ U ⊆ W, ((edges G U fun _ _ => True).card:ℝ) ≤ (1+η) * U.card) →
        (∑ s : Ω, ((edges G W (fun i j => B s W i ≠ B s W j)).card:ℝ)) /
          Fintype.card Ω ≤ ζ * W.card

theorem lemma101_semantic_of (root : Lemma101) : Lemma101Semantic := by
  intro d hd ζ hz
  obtain ⟨η,k,r,hη,hk,h⟩ := root d hd ζ hz
  refine ⟨η,r,hη,fun n G hG => ?_⟩
  have hdeg : Local.DegreeLE G d := by
    intro i
    have he : ((univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by ext; simp
    rw [← he,Set.ncard_coe_Finset]
    exact hG i
  obtain ⟨L,hD,hL,hC⟩ := h n G hdeg
  letI : NeZero k := ⟨hk.ne'⟩
  refine ⟨Seed k n,inferInstance,inferInstance,fun s W => block W (L s W),?_,?_,?_⟩
  · intro s W i
    refine ⟨fun hn => if_neg hn,fun hi => block_self _ _ hi,fun j hj => ?_⟩
    obtain ⟨hi,hj,he⟩ := (block_mem _ _ _ _).mp hj
    exact ⟨hj,(block_same _ _ hj hi).mpr he,hD s W i j hi hj he.symm⟩
  · intro s W Z i hl
    apply hL
    rintro j ⟨p,hp⟩
    exact hl j p hp
  intro W hW
  have hs : sparse G W η := by
    intro U hu
    rw [← edge_total]
    linarith [hW U hu]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [mul_sum]
  simp only [edge_cut]
  exact (hC W hs).trans_eq (by ring)

theorem lemma101_semantic_proved : Lemma101Semantic := lemma101_semantic_of lemma101_proved
end
end Transition
#print axioms Transition.lemma101_semantic_proved
