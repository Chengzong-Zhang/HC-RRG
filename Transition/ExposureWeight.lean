import Transition.ExposureDeviation
import Transition.Exposure

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool)

def fullStubHits (q : Pairing n d) (v : Fin n) :=
  (((remaining S B q) ×ˢ (univ : Finset (Fin d))).filter fun x => (q.val x).1 = v).card

def insertionSum (q : Pairing n d) (β : ℝ) :=
  ∑ v ∈ candidateVertices S B σ q, β ^ fullStubHits S B q v

set_option maxHeartbeats 800000 in
theorem exposure_insertion_sum (p : Pairing n d) (hSB : Disjoint S B)
    (q : ExposureAndIndependent S B σ p) (β : ℝ) :
    (∑ v : {v // v ∈ candidateVertices S B σ p},
      β ^ stubHits S B σ p (univ.map (remainingStubs S B σ p hSB)) q.val v.val) =
      insertionSum S B σ q.val β := by
  have hR : remaining S B p = remaining S B q.val := by
    rw [← residual_eq S B σ p, ← residual_eq S B σ q.val, q.property.1]
  have hC : candidateVertices S B σ p = candidateVertices S B σ q.val := by
    unfold candidateVertices
    rw [q.property.1]
  have hH (v : Fin n) :
      stubHits S B σ p (univ.map (remainingStubs S B σ p hSB)) q.val v =
        fullStubHits S B q.val v := by
    unfold stubHits fullStubHits
    rw [filter_map, card_map, ← hR]
    let e : ({i // i ∈ remaining S B p} × Fin d) ↪ Stub n d :=
      (Function.Embedding.subtype (· ∈ remaining S B p)).prodMap (Function.Embedding.refl _)
    have he : univ.map e = remaining S B p ×ˢ (univ : Finset (Fin d)) := by
      ext ⟨i,a⟩
      simp only [mem_map,mem_univ,true_and,mem_product,and_true]
      constructor
      · rintro ⟨⟨j,b⟩,h⟩
        have hh : j.val = i := congrArg Prod.fst h
        exact hh ▸ j.property
      · intro h
        exact ⟨(⟨i,h⟩,a),rfl⟩
    rw [← he, filter_map, card_map]
    rfl
  rw [insertionSum, ← hC]
  calc
    _ = ∑ v : {v // v ∈ candidateVertices S B σ p}, β ^ fullStubHits S B q.val v.val :=
      sum_congr rfl fun v _ => congrArg (β^·) (hH v.val)
    _ = _ := (Finset.sum_subtype _ (fun _ => Iff.rfl)
      (fun v => β ^ fullStubHits S B q.val v)).symm

set_option maxHeartbeats 2400000 in
theorem layer_fiber_weight_general (good : Record n d → Prop) (bad : Pairing n d → Prop)
    (w : Record n d → ℝ) {ε : ℝ} (hw : ∀ r, 0 ≤ w r) (hε : 0 ≤ ε)
    (tail : ∀ p : Pairing n d, ∀ hp : noInternalPairs S p,
      good (observe S B σ p) →
      (∑ q : ExposureAndIndependent S B σ p, if bad q.val then (1:ℝ) else 0) /
        Fintype.card (ExposureAndIndependent S B σ p) ≤ ε) :
    let s := univ.filter (noInternalPairs S : Pairing n d → Prop)
    (∑ p ∈ s.filter (fun p => good (observe S B σ p) ∧ bad p),
      w (observe S B σ p)) ≤ ε * ∑ p ∈ s, w (observe S B σ p) := by
  dsimp only
  let s := univ.filter (noInternalPairs S : Pairing n d → Prop)
  refine weighted_failure s _ (fun p => good (observe S B σ p) ∧ bad p) w hw _ ?_
  intro r
  let f := @Finset.filter (Pairing n d) (fun p => observe S B σ p = r)
    (fun _ => Classical.propDecidable _) s
  by_cases hg : good r
  swap
  · have hf : (f.filter (fun p => good (observe S B σ p) ∧ bad p)) = ∅ := by
      apply filter_false_of_mem
      intro p hp
      have he : p ∈ s ∧ observe S B σ p = r := by simpa only [f,mem_filter] using hp
      simp [he.2,hg]
    rw [hf,card_empty,Nat.cast_zero]
    positivity
  have he : (f.filter (fun p => good (observe S B σ p) ∧ bad p)) = f.filter bad := by
    apply filter_congr
    intro p hp
    have he : p ∈ s ∧ observe S B σ p = r := by simpa only [f,mem_filter] using hp
    simp [he.2,hg]
  rw [he]
  by_cases hf : f.Nonempty
  · obtain ⟨p,hp⟩ := hf
    have hmem : noInternalPairs S p ∧ observe S B σ p = r := by
      simpa only [f,s,mem_filter,mem_univ,true_and] using hp
    obtain ⟨hpi,hpr⟩ := hmem
    let e : ExposureAndIndependent S B σ p ≃ {q // q ∈ f} :=
      (Equiv.refl (Pairing n d)).subtypeEquiv fun q => by simp [f, s, hpr, and_comm]
    letI : Nonempty (ExposureAndIndependent S B σ p) := ⟨⟨p,rfl,hpi⟩⟩
    have h₀ : (0:ℝ) < Fintype.card (ExposureAndIndependent S B σ p) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hc : Fintype.card (ExposureAndIndependent S B σ p) = f.card :=
      (Fintype.card_congr e).trans (Fintype.card_coe f)
    have hp' : good (observe S B σ p) := hpr.symm ▸ hg
    have h := (div_le_iff₀ h₀).mp (tail p hpi hp')
    show ((f.filter bad).card:ℝ) ≤ ε * f.card
    calc
      _ = ∑ q ∈ f, if bad q then (1:ℝ) else 0 := (sum_boole bad f).symm
      _ = ∑ q : {q // q ∈ f}, if bad q.val then (1:ℝ) else 0 :=
        Finset.sum_subtype f (fun _ => Iff.rfl) _
      _ = ∑ q : ExposureAndIndependent S B σ p, if bad q.val then (1:ℝ) else 0 :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ ≤ _ := h.trans_eq (congrArg (fun k : ℕ => ε * (k:ℝ)) hc)
  · rw [not_nonempty_iff_eq_empty] at hf
    change ((f.filter bad).card:ℝ) ≤ ε * f.card
    simp [hf]

theorem layer_fiber_weight (good : Record n d → Prop) (bad : Pairing n d → Prop)
    {w ε : ℝ} (hw : 0 ≤ 1+w) (hε : 0 ≤ ε)
    (tail : ∀ p : Pairing n d, ∀ hp : noInternalPairs S p,
      good (observe S B σ p) →
      (∑ q : ExposureAndIndependent S B σ p, if bad q.val then (1:ℝ) else 0) /
        Fintype.card (ExposureAndIndependent S B σ p) ≤ ε) :
    let s := univ.filter (noInternalPairs S : Pairing n d → Prop)
    (∑ p ∈ s.filter (fun p => good (observe S B σ p) ∧ bad p),
      (1+w)^(remaining S B p).card) ≤ ε * ∑ p ∈ s, (1+w)^(remaining S B p).card := by
  simp only [← residual_eq S B σ]
  exact layer_fiber_weight_general S B σ good bad (fun r => (1+w)^(residual S r).card)
    (fun _ => pow_nonneg hw _) hε tail

end
end Transition
