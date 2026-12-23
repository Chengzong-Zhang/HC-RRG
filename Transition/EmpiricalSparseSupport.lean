import Transition.EmpiricalUnicyclicBalls
import Transition.SmallSupportBinomial
import P8Hardcore.PairingPrescribedEdges

namespace Transition.Empirical
open Classical Finset P8Hardcore Filter
noncomputable section

private def edgeThreshold (η : ℝ) (h : ℕ) : ℕ := ⌈(1+η)*(h:ℝ)⌉₊

private def supportEmbedding {n d : ℕ} (S : Finset (Fin n)) :
    (S × Fin d) ↪ HalfEdge n d :=
  (Function.Embedding.subtype (· ∈ S)).prodMap (Function.Embedding.refl (Fin d))

private def denseSupport {n d : ℕ} (p : P8Hardcore.Pairing (HalfEdge n d))
    (S : Finset (Fin n)) (j : ℕ) : Prop :=
  ∃ E : Finset ((S × Fin d) × (S × Fin d)),
    E.card = j ∧ P8Hardcore.Pairing.DisjointPairs E ∧ P8Hardcore.Pairing.MatchesPairs (supportEmbedding S) E p

private theorem denseSupport_of_realizes {n d : ℕ} {G : Graph n}
    {p : P8Hardcore.Pairing (HalfEdge n d)} (hp : P8Hardcore.Realizes G p)
    (S : Finset (Fin n)) {j : ℕ} (hj : j ≤ (inducedEdges G S).card) : denseSupport p S j := by
  obtain ⟨e,q,he⟩ := P8Hardcore.Pairing.embeddedPairs_of_inducedEdges hp S j hj
  exact P8Hardcore.Pairing.disjointPairs_of_embedded (supportEmbedding S) e q p he

private theorem fixed_support_count {n d h j m : ℕ} (hc : n*d = 2*m) (hj : 2*j ≤ m) :
    P8Hardcore.Pairing.uniformPairingProb (fun p : P8Hardcore.Pairing (HalfEdge n d) =>
      ∃ S : Finset (Fin n), S.card = h ∧ denseSupport p S j) ≤
      (n.choose h:ℝ)*(((h*d)^2).choose j:ℝ)*(1/(m:ℝ))^j := by
  let W := (univ : Finset (Fin n)).powersetCard h
  have he : (fun p : P8Hardcore.Pairing (HalfEdge n d) =>
    ∃ S : Finset (Fin n), S.card = h ∧ denseSupport p S j) =
      fun p => ∃ S ∈ W, denseSupport p S j := by
    funext p
    simp only [W,mem_powersetCard,subset_univ,true_and]
  rw [he]
  refine (P8Hardcore.Pairing.uniformPairingProb_union_le W (fun S p => denseSupport p S j)).trans ?_
  have hcard : Fintype.card (HalfEdge n d) = 2*m := by simpa [HalfEdge] using hc
  calc
    _ ≤ ∑ _ ∈ W, (((h*d)^2).choose j:ℝ)*(1/(m:ℝ))^j := by
      refine sum_le_sum fun S hS => ?_
      have hSh : S.card = h := (mem_powersetCard.mp hS).2
      simpa only [denseSupport,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hSh] using
        P8Hardcore.Pairing.disjointMatches_probability_le (supportEmbedding S) hcard hj
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,mul_assoc]

private theorem oriented_edges_card {n : ℕ} (G : Graph n) (S : Finset (Fin n)) :
    ((S ×ˢ S).filter (fun e => G.Adj e.1 e.2 ∧ e.1 < e.2)).card =
      (inducedEdges G S).card := by
  refine card_bij (fun e _ => Sym2.mk e) ?_ ?_ ?_
  · intro e he
    obtain ⟨hs,hadj,_⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hs
    exact (mem_inducedEdges G).mpr ⟨hadj,h₁,h₂⟩
  · intro e he f hf hef
    have hlt := (mem_filter.mp he).2.2
    have hlt' := (mem_filter.mp hf).2.2
    rcases Sym2.eq_iff.mp hef with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · rw [← h₂,← h₁] at hlt'
      exact False.elim (lt_asymm hlt hlt')
  · intro e he
    induction e using Sym2.ind with
    | h i j =>
      obtain ⟨hadj,hi,hj⟩ := (mem_inducedEdges G).mp he
      rcases lt_or_gt_of_ne hadj.ne with h | h
      · exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hadj,h⟩,rfl⟩
      · exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,hadj.symm,h⟩,
          Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩

private theorem threshold_admissible {n d h m : ℕ} {η ρ : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hs : (h:ℝ) ≤ ρ*n) (hρ : ρ ≤ d/(4*(2+η))) (hc : n*d = 2*m) :
    2*edgeThreshold η h ≤ m := by
  have hh₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hnon : 0 ≤ (1+η)*(h:ℝ) := by positivity
  have hj : (edgeThreshold η h:ℝ) ≤ (2+η)*h := by
    have hceil := Nat.ceil_lt_add_one hnon
    unfold edgeThreshold
    nlinarith only [hceil,hh₁]
  have hd : (2+η)*ρ ≤ (d:ℝ)/4 := by
    have h := (le_div_iff₀ (show 0 < 4*(2+η) by positivity)).mp hρ
    nlinarith only [h]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hbound := (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2+η by positivity)).trans
    (show (2+η)*(ρ*n) ≤ ((d:ℝ)/4)*n by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd hn)
  have hcast : (n:ℝ)*d = 2*m := by exact_mod_cast hc
  exact_mod_cast (show 2*(edgeThreshold η h:ℝ) ≤ m by nlinarith only [hj,hbound,hcast])

theorem sparse_whp (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0:ℝ), WithHighProbabilityDegree d
      (fun n G => Native81.sparse G η (ρ*n)) := by
  obtain ⟨ρ,hρ,hbudget,hcap,hbase⟩ := support_count_radius d hd hη
  refine ⟨ρ,hρ,?_⟩
  intro ε hε
  obtain ⟨α,hα,hSimple⟩ := simplicityInput_proved d
  let C := supportPairBase d
  let T := α*ε/8
  have hT : 0 < T := by unfold T; positivity
  have hC : 0 < C := by unfold C supportPairBase; positivity
  apply eventually_atTop.mp
  filter_upwards [hSimple,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C/T^2))] with n hsimple hsize
  intro heven hdn
  have hn : 0 < n := hd.trans hdn
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨m,hm⟩ := heven
  have hc : n*d = 2*m := by omega
  let E (G : Graph n) := Native81.sparse G η (ρ*n)
  let W := (range (n+1)).filter fun (h : ℕ) => 0 < h ∧ (h:ℝ) ≤ ρ*n
  let bad (h : ℕ) (p : P8Hardcore.Pairing (HalfEdge n d)) :=
    ∃ S : Finset (Fin n), S.card = h ∧ denseSupport p S (edgeThreshold η h)
  refine regularGraph_probability_of_pairing d n E α ε hα hε.le
    ((function_simplicity_eq n d) ▸ hsimple ⟨m,hm⟩) ?_
  have hsub := P8Hardcore.Pairing.simpleAndFailureProbability_le_witness E
    (fun p => ∃ h ∈ W, bad h p) (fun p hp => by
      simp only [E,Native81.sparse,not_forall,Classical.not_imp,not_le] at hp
      obtain ⟨S,hs,hbad⟩ := hp
      have heq : ((S ×ˢ S).filter (fun e => (P8Hardcore.graphOfSimplePairing p).val.Adj e.1 e.2 ∧
          e.1 < e.2)).card = (inducedEdges (P8Hardcore.graphOfSimplePairing p).val S).card :=
        oriented_edges_card _ _
      rw [heq] at hbad
      have hj : edgeThreshold η S.card ≤
          (inducedEdges (P8Hardcore.graphOfSimplePairing p).val S).card :=
        Nat.ceil_le.mpr hbad.le
      have hS : 0 < S.card := by
        by_contra! h
        have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
        simp [he,inducedEdges] at hbad
      have hnS : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin _)
      exact ⟨S.card,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnS),hS,hs⟩,
        S,rfl,denseSupport_of_realizes p.property.choose_spec S hj⟩)
  refine hsub.trans ((P8Hardcore.Pairing.uniformPairingProb_union_le W bad).trans ?_)
  calc
    _ ≤ ∑ h ∈ W, (1/2:ℝ)^h * Real.sqrt (C/n) * h := by
      refine sum_le_sum fun h hW => ?_
      obtain ⟨hh,hs⟩ := (mem_filter.mp hW).2
      exact (fixed_support_count hc (threshold_admissible hη hh hs hbudget hc)).trans
        (support_count_bound hd hn hh hc hη hρ hs hcap hbase (Nat.le_ceil _))
    _ ≤ ∑ h ∈ range (n+1), (1/2:ℝ)^h * Real.sqrt (C/n) * h :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.sqrt (C/n) * ∑ h ∈ range (n+1), (1/2:ℝ)^h * (h:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun h _ => by ring
    _ ≤ T*8 := by
      have h : C/(n:ℝ) ≤ T^2 := (div_le_iff₀ hnr).mpr
        (((div_le_iff₀ (sq_pos_of_pos hT)).mp hsize).trans_eq (mul_comm _ _))
      exact mul_le_mul ((Real.sqrt_le_iff).mpr ⟨hT.le,h⟩)
        (small_support_geometric _) (by positivity) hT.le
    _ = α*ε := by unfold T; ring

end
end Transition.Empirical

#print axioms Transition.Empirical.sparse_whp
