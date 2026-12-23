import Transition.EmpiricalBallTree
import Transition.PairingBridge
import Mathlib.Data.Nat.Choose.Bounds

namespace Transition.Empirical
open P8Hardcore Finset Filter SimpleGraph Part
open scoped Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000

private def countConstant (d k : ℕ) : ℝ :=
  ((k*d:ℕ):ℝ)^(2*k) * Fintype.card (P8Hardcore.Pairing (Fin (2*k))) * (2/(d:ℝ))^k

private theorem dense_pairing_expectation {d n m : ℕ} (M : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hN : n*d = 2*m) (hm : 2*M ≤ m) :
    (∑ p : SimplePairing n d, ((denseSupports (graphOfSimplePairing p).val M).card:ℝ)) /
      Fintype.card (P8Hardcore.Pairing (HalfEdge n d)) ≤ ∑ k ∈ range (M+1), countConstant d k := by
  let P := Fintype.card (P8Hardcore.Pairing (HalfEdge n d))
  let U := univ.filter fun S : Finset (Fin n) => S.card ≤ M
  let w (S : Finset (Fin n)) (p : SimplePairing n d) : ℝ :=
    if S.card ≤ (inducedEdges (graphOfSimplePairing p).val S).card then 1 else 0
  have hcount (p : SimplePairing n d) :
      ((denseSupports (graphOfSimplePairing p).val M).card:ℝ) = ∑ S ∈ U, w S p := by
    unfold w
    rw [← sum_filter, filter_filter]
    simp [denseSupports,U]
  have hbound (S : Finset (Fin n)) (hS : S ∈ U) :
      (∑ p, w S p)/P ≤ countConstant d S.card / (n:ℝ)^S.card := by
    have hk : 2*S.card ≤ m := (Nat.mul_le_mul_left 2 (mem_filter.mp hS).2).trans hm
    have hh := regular_support_pairing_bound S hN hk
    have hn₀ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd₀ : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hm₀ : (m:ℝ) = n*d/2 := by
      have h : (n:ℝ)*d = 2*m := by exact_mod_cast hN
      linarith only [h]
    have hcoef : 1/(m:ℝ) = (2/(d:ℝ)) / n := by
      rw [hm₀]
      field_simp [hn₀,hd₀] <;> ring
    rw [hcoef,div_pow,← mul_div_assoc] at hh
    have hprob : (∑ p, w S p)/P =
        simpleAndFailureProbability d n (fun G => (inducedEdges G S).card < S.card) := by
      unfold simpleAndFailureProbability simplePairingCount
      simp [w,P,← sum_filter,not_lt]
    rw [hprob]
    exact hh
  simp_rw [hcount]
  rw [sum_comm, sum_div]
  refine (sum_le_sum fun S hS => hbound S hS).trans ?_
  have hmap (S : Finset (Fin n)) (hS : S ∈ U) : S.card ∈ range (M+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun k hk => ?_
  have hU : U.filter (fun S => S.card = k) = (univ : Finset (Fin n)).powersetCard k := by
    ext S
    have hkm : k ≤ M := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [U,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    exact ⟨And.right, fun h => ⟨h.le.trans hkm,h⟩⟩
  have he (S : Finset (Fin n)) (hS : S ∈ U.filter (fun S => S.card = k)) :
      countConstant d S.card/(n:ℝ)^S.card = countConstant d k/(n:ℝ)^k := by
    rw [(mem_filter.mp hS).2]
  rw [sum_congr rfl he,hU,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  have hc : (n.choose k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
  have hnp : 0 < (n:ℝ)^k := pow_pos (Nat.cast_pos.mpr hn) _
  have hdense : 0 ≤ countConstant d k := by unfold countConstant; positivity
  rw [← mul_div_assoc, mul_comm (n.choose k:ℝ)]
  exact (div_le_iff₀ hnp).mpr (mul_le_mul_of_nonneg_left hc hdense)

theorem dense_support_whp (d : ℕ) (hd : 0 < d) (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    WithHighProbabilityDegree d (fun n G => ((denseSupports G M).card:ℝ) ≤ ε*n) := by
  intro η hη
  obtain ⟨α,hα,hS⟩ := simplicityInput_proved d
  let C := ∑ k ∈ range (M+1), countConstant d k
  apply eventually_atTop.mp
  filter_upwards [hS,eventually_ge_atTop (4*M+1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C/(α*η*ε)))] with n hs hn hlarge
  intro heven hdn
  obtain ⟨m,hm⟩ := heven
  have hd' : 1 ≤ d := hd
  have hnm : n ≤ n*d := by simpa using Nat.mul_le_mul_left n hd'
  have hm' : 2*M ≤ m := by omega
  have hN : n*d = 2*m := by omega
  let E (G : Graph n) := ((denseSupports G M).card:ℝ) ≤ ε*n
  let P := Fintype.card (P8Hardcore.Pairing (HalfEdge n d))
  have hbound := dense_pairing_expectation M hd (hd.trans hdn) hN hm'
  refine regularGraph_probability_of_pairing d n E α η hα hη.le
    ((function_simplicity_eq n d) ▸ hs ⟨m,hm⟩) ?_
  have hmark : ε*n * simpleAndFailureProbability d n E ≤ C := by
    refine le_trans ?_ hbound
    unfold simpleAndFailureProbability simplePairingCount
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg P)
    rw [← sum_boole, mul_sum]
    refine sum_le_sum fun p _ => ?_
    by_cases hp : E (graphOfSimplePairing p).val
    · simp [hp]
    · simpa [hp,E] using (le_of_lt (lt_of_not_ge hp))
  have hpos : 0 < ε*n := mul_pos hε (Nat.cast_pos.mpr (hd.trans hdn))
  have hC : C ≤ α*η*(ε*n) := calc
    C ≤ (n:ℝ)*(α*η*ε) := (div_le_iff₀ (by positivity : 0 < α*η*ε)).mp hlarge
    _ = _ := by ring
  exact ((le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hmark)).trans
    ((div_le_iff₀ hpos).mpr hC)

/-- At each fixed radius, a uniform regular graph has an arbitrarily small
fraction of vertices whose induced ball is not a tree. -/
theorem locally_tree_whp (d r : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    WithHighProbabilityDegree d (fun n G =>
      ((univ.filter (fun i : Fin n =>
        ¬ (G.induce (↑(ball G r i) : Set (Fin n))).IsAcyclic)).card:ℝ) ≤ ε*n) := by
  let M := (d+1)^r
  have hM : 0 < (M:ℝ) := by dsimp [M]; positivity
  intro η hη
  obtain ⟨N,hN⟩ := dense_support_whp d hd M (ε/M) (div_pos hε hM) η hη
  refine ⟨N,fun n hn he hdn => (hN n hn he hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card fun G hG => ?_
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hcount : (((univ.filter (fun i : Fin n =>
        ¬ (G.val.induce (↑(ball G.val r i) : Set (Fin n))).IsAcyclic)).card:ℕ):ℝ) ≤
      M*((denseSupports G.val M).card:ℝ) := by
    exact_mod_cast cyclic_ball_count G.val (fun i => (G.property i).le) r
  refine hcount.trans ?_
  have hu := mul_le_mul_of_nonneg_left (mem_filter.mp hG).2 hM.le
  convert hu using 1
  field_simp [hM.ne'] <;> ring

end
end Transition.Empirical

#print axioms Transition.Empirical.dense_support_whp
#print axioms Transition.Empirical.locally_tree_whp

