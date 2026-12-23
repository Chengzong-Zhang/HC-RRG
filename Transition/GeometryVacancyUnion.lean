import Transition.GeometryVacancyGraph
import Transition.RelaxedPartition

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {C : Type} [Fintype C]

theorem simple_union {T : Type} (I : Finset T) (E : T → Graph n → Prop)
    (P : Graph n → Prop) (hP : ∀ G, (∀ i ∈ I, E i G) → P G)
    (q : T → ℝ) (h : ∀ i ∈ I, simpleAndFailureProbability d n (E i) ≤ q i) :
    simpleAndFailureProbability d n P ≤ ∑ i ∈ I, q i := by
  let F (R : Graph n → Prop) := univ.filter
    (fun p : SimplePairing n d => ¬ R (graphOfSimplePairing p).val)
  have he (R : Graph n → Prop) :
      simplePairingCount d n (fun G => ¬R G) = (F R).card := by
    unfold simplePairingCount F
    apply congrArg Finset.card
    ext p
    simp only [mem_filter]
  have hf : F P ⊆ I.biUnion (fun i => F (E i)) := by
    intro p hp
    by_contra hn
    apply (mem_filter.mp hp).2
    apply hP
    intro i hi
    by_contra hb
    exact hn (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hb⟩⟩)
  refine le_trans ?_ (sum_le_sum h)
  simp only [simpleAndFailureProbability,he,← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hf).trans card_biUnion_le))
    (Nat.cast_nonneg _)

def extendColor (H : Finset (Fin n)) (blank : C) (a : Inside H → C) (i : Fin n) :=
  if hi : i ∈ H then a ⟨i,hi⟩ else blank

def supportedControl (j : ℕ) (blank : C) (E : Finset (Fin n) → (Fin n → C) → Graph n → Prop)
    (G : Graph n) :=
  ∀ H, H.card ≤ j → ∀ f, (∀ i ∉ H, f i = blank) → E H f G

theorem union_support {j : ℕ} (blank : C) (E : Finset (Fin n) → (Fin n → C) → Graph n → Prop)
    {q : ℝ} (h : ∀ H, H.card ≤ j → ∀ f, (∀ i ∉ H, f i = blank) →
      simpleAndFailureProbability d n (E H f) ≤ q) :
    simpleAndFailureProbability d n (supportedControl j blank E) ≤
      (∑ i ∈ range (j+1), (n.choose i:ℝ) * (Fintype.card C:ℝ)^i) * q := by
  rw [sum_mul]
  refine simple_union (range (j+1))
    (fun i G => ∀ H ∈ powersetCard i (univ : Finset (Fin n)),
      ∀ a, E H (extendColor H blank a) G) _ ?_ _ ?_
  · intro G hG H hH f hf
    have hg := hG H.card (mem_range.mpr (Nat.lt_succ_of_le hH)) H
      (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩) (fun i => f i.val)
    have he : extendColor H blank (fun i => f i.val) = f := by
      funext i
      by_cases hi : i ∈ H <;> simp [extendColor,hi,hf]
    rwa [he] at hg
  intro i hi
  refine (simple_union (powersetCard i (univ : Finset (Fin n)))
    (fun H G => ∀ a, E H (extendColor H blank a) G) _ (fun _ h => h)
    (fun _ => (Fintype.card C:ℝ)^i*q) ?_).trans_eq ?_
  · intro H hH
    have he := (mem_powersetCard.mp hH).2
    refine (simple_union univ (fun a => E H (extendColor H blank a)) _
      (fun _ hh a => hh a (mem_univ _)) (fun _ => q) ?_).trans_eq ?_
    · intro a _
      exact h H (he.le.trans (Nat.le_of_lt_succ (mem_range.mp hi))) _
        (fun i hi => by simp [extendColor,hi])
    · simp [nsmul_eq_mul,Fintype.card_fun,Inside,he]
  · simp [card_powersetCard,nsmul_eq_mul,mul_assoc]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.union_support
