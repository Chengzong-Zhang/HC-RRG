import Transition.GeometrySmallTail
import Transition.GeometryLargeProfile

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ} {G : P8Hardcore.Graph n}

def SmallCut (d n : ℕ) (G : P8Hardcore.Graph n) :=
  ∀ S : Finset (Fin n), (S.card:ℝ) ≤ N n d → P8Hardcore.cutCount G S S ≤ 990*L d*S.card

theorem cut_small_witness (p : SimpleFunctionPairing n d)
    (hf : ¬ SmallCut d n (graphOfPairing p).val) : smallFailure d n p.val := by
  unfold SmallCut at hf
  push_neg at hf
  obtain ⟨S,hS,hbad⟩ := hf
  have hpos : 0 < S.card := by
    by_contra! hh
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)] at hbad
    simp [P8Hardcore.cutCount] at hbad
  have hSn := (card_le_univ S).trans_eq (Fintype.card_fin n)
  refine ⟨S.card,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hSn),hpos,hS⟩,
    S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
  unfold smallBad matchedStubs
  rw [jointEdges_pairing,jointEdges_cut]
  exact hbad

theorem cut_small_decay (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*(((n:ℝ)*d+1)^3*(1/(n:ℝ)^10)) ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop
      (2*((d:ℝ)+1)^3/ε))] with n hn hb
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)+1 ≤ 2*n := by linarith
  have h₂ : (n:ℝ)*d+1 ≤ ((d:ℝ)+1)*n := by linarith
  have h₃ := mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
  have h₄ : 2*((d:ℝ)+1)^3 ≤ ε*n := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp hb
  rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^10)]
  refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hn' (by decide : 5 ≤ 10)) hε.le))
  linarith only [mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (n:ℝ)^4)]

theorem cut_small_whp (hd : 0 < d) (hL : 1 ≤ L d) :
    P8Hardcore.WithHighProbabilityDegree d (SmallCut d) := by
  apply function_pairing_whp d _ (smallFailure d)
  · exact fun _ p hf => cut_small_witness p hf
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ),cut_small_decay d hε] with n hn h he
    exact (small_union hn hd hL he).trans h

theorem cut_small_transfer (h : SmallCut d n G) (hL : 1 ≤ L d)
    (S T : Finset (Fin n)) (hs : (S.card:ℝ)+T.card ≤ N n d) :
    |P8Hardcore.cutCount G S T-(S.card:ℝ)*T.card/N n d| ≤ 1000*L d*(S.card+(T.card:ℝ)) := by
  have hU : ((S ∪ T).card:ℝ) ≤ S.card+(T.card:ℝ) := by exact_mod_cast card_union_le S T
  have h₀ : 0 ≤ L d := by linarith
  have h₁ : 0 ≤ (S.card:ℝ)+T.card := by positivity
  have h₂ : 0 ≤ P8Hardcore.cutCount G S T := by rw [← jointEdges_cut]; positivity
  have h₃ : P8Hardcore.cutCount G S T ≤ P8Hardcore.cutCount G (S ∪ T) (S ∪ T) := by
    rw [← jointEdges_cut,← jointEdges_cut]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx',ha⟩ := mem_filter.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp hx'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _ hu,mem_union_right _ hv⟩,ha⟩
  have h₄ : (S.card:ℝ)*T.card/N n d ≤ S.card := by
    have hN : 0 ≤ N n d := h₁.trans hs
    rcases hN.eq_or_lt with hz|hz
    · rw [← hz,div_zero]; positivity
    · apply (div_le_iff₀ hz).mpr
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) S.card]) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hL h₁
  have h₆ : 0 ≤ (S.card:ℝ)*T.card/N n d := by unfold N; positivity
  rw [abs_le]
  constructor
  · linarith only [h₂,h₄,h₅,h₁,Nat.cast_nonneg (α:=ℝ) T.card]
  · linarith only [h₃,h₅,h₁,h₆,h _ (hU.trans hs),mul_le_mul_of_nonneg_left hU h₀]

end
end Transition
#print axioms Transition.cut_small_whp

