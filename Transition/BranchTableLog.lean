import Transition.BranchTableEntropy
import Transition.BranchTableStirling

namespace Transition.EdgeTable
noncomputable section
open Classical Finset Relaxed Relaxed.Endpoint Real
set_option maxHeartbeats 1600000
variable {A C : Type} [Fintype A] [Fintype C]

theorem numerator_log (f : A → C) (hn : 0 < Fintype.card A) :
    let u := Real.log ((∏ c, (colorCount f c).factorial:ℕ):ℝ)
    let v := ∑ c, factMain (colorCount f c)
    v ≤ u ∧ u ≤ v + Fintype.card C*(1+Real.log (Fintype.card A)) := by
  have hh (c) : colorCount f c ≤ Fintype.card A :=
    (single_le_sum (f:=colorCount f) (fun i _ => Nat.zero_le _) (mem_univ c)).trans_eq
      (sum_colorCount f)
  dsimp only
  rw [Nat.cast_prod,Real.log_prod _ _ (fun c _ => Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]
  refine ⟨sum_le_sum (fun c _ => (fact_small (hh c) hn).1),?_⟩
  have h := sum_le_sum (s:=univ) (fun c _ => (fact_small (hh c) hn).2)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  simpa only [mul_add] using h

theorem matching_log (p : Match A) (hn : 0 < Fintype.card A) :
    let u := 2*Real.log (Fintype.card (Match A))
    let v := factMain (Fintype.card A)
    v - 2*(1+Real.log (Fintype.card A)) ≤ u ∧
      u ≤ v + 2*(1+Real.log (Fintype.card A)) := by
  let N := Fintype.card A
  let m := N/2
  have he : Even N := by
    have hh := Fintype.card_congr (ends (fun _ : A => (0:Fin 1)) p)
    rw [Fintype.card_prod,Fintype.card_bool] at hh
    exact ⟨Fintype.card (Head (fun _ : A => (0:Fin 1)) p),by unfold N; omega⟩
  have hm : N = 2*m := by obtain ⟨k,hk⟩ := he; unfold m; omega
  have h0 : Fintype.card (Match A)*(2^m*m.factorial) = N.factorial := by
    have hh := P8Hardcore.Pairing.pair_factorial m hm
    rw [Nat.card_eq_fintype_card,← hm] at hh
    rw [mul_comm (2^m),← mul_assoc]
    exact hh
  have hp : 0 < (Fintype.card (Match A):ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hq : 0 < 2^m*m.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  have hh := congrArg (fun x : ℕ => Real.log x) h0
  simp only [Nat.cast_mul (Fintype.card (Match A)) _,Real.log_mul hp.ne' (Nat.cast_ne_zero.mpr hq.ne')] at hh
  have h₁ := fact_small (le_refl N) hn
  have h₂ := double_factorial_error hn (le_refl N) he
  dsimp only
  unfold m N at *
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hh]

variable [LinearOrder C] (f : A → C) (p : Match A)

def tableProb := (Fintype.card (Orbit f p):ℝ)/Fintype.card (Match A)

theorem tableProb_pos : 0 < tableProb f p := by
  have hp : 0 < (Fintype.card (Match A):ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have ho : 0 < (Fintype.card (Orbit f p):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨p,rfl⟩⟩)
  exact div_pos ho hp

theorem tableProb_log (hn : 0 < Fintype.card A) :
    let R := empirical (label f p)
    let Q := empirical f
    |Real.log (tableProb f p) + Fintype.card A * kl R (fun c => Q c.1 * Q c.2)/2| ≤
      (Fintype.card C + Fintype.card (C × C) + 1 : ℝ) * (1+Real.log (Fintype.card A)) := by
  have hp : 0 < (Fintype.card (Match A):ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have ho : 0 < (Fintype.card (Orbit f p):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨p,rfl⟩⟩)
  have he := table_count_unpacked f p
  rw [count_denominator] at he
  have hh := congrArg (fun x : ℕ => Real.log x) he
  simp only [Nat.cast_mul (Fintype.card (Orbit f p)) _,
    Real.log_mul ho.ne' (Nat.cast_ne_zero.mpr (denominator_pos _).ne')] at hh
  have h₁ := numerator_log f hn
  have h₂ := log_denominator f p hn
  have h₃ := matching_log p hn
  have h₄ := main_identity f p hn
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ Fintype.card A)
  have hv : 0 ≤ (Fintype.card C:ℝ)*(1+Real.log (Fintype.card A)) := by positivity
  have hw : 0 ≤ (Fintype.card (C × C):ℝ)*(1+Real.log (Fintype.card A)) := by positivity
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  rw [tableProb,Real.log_div ho.ne' hp.ne',abs_le]
  constructor <;> linarith only [hh,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄,hv,hw]

variable {n d : ℕ}

def pairing_event_equiv (f : Stub n d → C) (p : Match (Stub n d)) :
    {q : Pairing n d // colorCount (label f p) = colorCount (label f (pairingEquiv n d q))} ≃
      Orbit f p :=
  (pairingEquiv n d).subtypeEquiv (fun _ => Iff.rfl)

def fourColorOrder : LinearOrder Color :=
  LinearOrder.lift' (Fintype.equivFin Color) (Fintype.equivFin Color).injective

attribute [local instance] fourColorOrder

/-- The finite pairing probability of one prescribed feasible table.
The coefficient 21 comes from four vertex colors and sixteen oriented pairs. -/
theorem four_color_table_log (f : Stub n d → Color) (p : Match (Stub n d))
    (hn : 0 < n) (hd : 0 < d) :
    let R := empirical (label f p)
    let Q := empirical f
    let P := tableProb f p
    |Real.log P + (n:ℝ)*d*kl R (fun c => Q c.1 * Q c.2)/2| ≤
      21*(1+Real.log ((n:ℝ)*d)) := by
  dsimp only
  have hN : 0 < Fintype.card (Stub n d) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.mul_pos hn hd
  have h := tableProb_log f p hN
  norm_num [Color, Fintype.card_prod] at h
  exact h

end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.tableProb_log
#print axioms Transition.EdgeTable.four_color_table_log

