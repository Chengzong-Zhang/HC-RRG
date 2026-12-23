import Transition.RelaxedFirstMoment
import Transition.RelaxedUnion
import Transition.RelaxedInputs

namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {s : ℝ}

def AvoidBound : Prop :=
  ∀ {n d : ℕ} (S : Finset (Fin n)), 0 < n → 0 < d → Even (n*d) →
    uniformFunctionPairingProb n d (noInternalPairs S) ≤
      ((n:ℝ)*d+1)^4 * (1 - (S.card:ℝ)^2/n^2)^(n*d/2)

def oversized (d : ℕ) (s : ℝ) (n : ℕ) (p : Transition.Pairing n d) :=
  ∃ S ∈ powersetCard (upperIndex n d s) univ, noInternalPairs S p

theorem oversized_prob (h : AvoidBound) (hn : 0 < n) (hd : 0 < d)
    (hl : 0 < L d) (hs : Scale d s) (hlo : L d ≤ s) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (oversized d s n) ≤
      ((n:ℝ)*d+1)^4 * exp (-(zeta d/(4*d))*n) := by
  let k := upperIndex n d s
  have ha := union_prob (n:=n) (d:=d) (powersetCard k univ)
    noInternalPairs (q:=((n:ℝ)*d+1)^4 * (1-(k:ℝ)^2/n^2)^(n*d/2))
    (fun S hS => by rw [← (mem_powersetCard.mp hS).2]; exact h S hn hd he)
  refine le_trans ha ?_
  rw [card_powersetCard,card_univ,Fintype.card_fin,mul_left_comm]
  by_cases hk : k ≤ n
  · exact mul_le_mul_of_nonneg_left (first_moment hn hd hl he hs hlo rfl hk) (by positivity)
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,mul_zero]
    positivity

theorem oversized_witness (hs : Scale d s) (hl : 0 < L d) (p : SimpleFunctionPairing n d)
    (hf : ¬ ∀ X : State (graphOfPairing p).val,
      (X.val.card:ℝ) ≤ (s + zeta d/(2*L d))*N n d) :
    oversized d s n p.val := by
  push_neg at hf
  obtain ⟨X,hX⟩ := hf
  have hk : upperIndex n d s ≤ X.val.card := by
    unfold upperIndex
    have hp := hs.1
    have hh : 0 ≤ (s + zeta d/(2*L d))*N n d := by unfold zeta N; positivity
    exact Nat.succ_le_of_lt ((Nat.floor_lt hh).mpr hX)
  obtain ⟨S,hS,hk'⟩ := exists_subset_card_eq hk
  exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hk'⟩,no_pairs p S
    (X.property.mono fun _ h => hS h)⟩

theorem independent_upper_of_avoid (h : AvoidBound) : IndependenceUpper := by
  filter_upwards [large_degree] with d hd
  obtain ⟨s,hs,hlo,_⟩ := scale_exists_bounds hd.1 hd.2
  have hL : 0 < L d := by linarith [hd.2]
  have hd' := hd.1
  have hpos : 0 < zeta d/(4*d) := by unfold zeta; positivity
  apply function_pairing_whp d _ (oversized d s)
  · intro n p hf
    apply oversized_witness hs hL p
    intro hh
    apply hf
    intro s' hs'
    rw [scale_unique hd.1 hs' hs]
    exact hh
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ),poly_decay d hpos hε] with n hn h₁ he
    exact le_trans (oversized_prob h hn hd' hL hs (by linarith) he) h₁
end
end Transition.Relaxed
