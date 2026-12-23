import Transition.GeometryVacancyFieldTailEnergy
import Transition.GeometryExpand

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

private theorem high_eventual {τ p : ℝ} {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 p))
    (hp : p ≠ τ) :
    (fun k => highIndicator τ (f k)) =ᶠ[atTop] fun _ => highIndicator τ p := by
  rcases lt_or_gt_of_ne hp with h|h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with k hk
    simp [highIndicator,not_lt_of_ge h.le,not_lt_of_ge hk.le]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with k hk
    simp [highIndicator,h,hk]

private theorem row_high_count {n : ℕ} (G : Graph n) (p : Fin n → ℝ) (τ : ℝ) (i : Fin n) :
    Field.row G (highIndicator τ ∘ p) i =
      (degreeInto G (univ.filter fun j => τ < p j) i:ℝ) := by
  unfold Field.row Field.neighbors degreeInto
  simp only [Function.comp_apply,highIndicator,← sum_filter,filter_filter]
  rw [← sum_boole]
  simp only [sum_boole,mem_filter,true_and,mem_univ,and_comm,sum_const,nsmul_eq_mul,mul_one]

/-- At least 0.9 d P_H of the actual tail root mass has a low center and
exactly one high neighbor. The graph size slack is used before the limit. -/
theorem CoverLimit.tail_solo_mass (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) {l β τ : ℝ} {R : ℕ → ℕ}
    {x : (V → Bool) → Star d} (hd : 0 < d)
    (hn : ∀ᶠ k in atTop, 0 < n k)
    (he : ∀ᶠ k in atTop, UniqueExpansion (β/100) d (n k) (F k))
    (hno : ∀ᵐ ω ∂ν, Nonatom τ (x ω))
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω))) :
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    (d:ℝ)*P ≤ 2*y d β →
    0.9*(d:ℝ)*P ≤ ∫ ω, if (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1
      then 1 else 0 ∂ν := by
  intro P hP
  let a := highIndicator τ
  let Q := fun z w : ℝ => if z = 0 ∧ w = 1 then (1:ℝ) else 0
  obtain ⟨φ,hφ,hdiag⟩ := h.tail_aggregate_diagonal rev (l:=l) (R:=R) (x:=x)
  let p := fun k => fieldMsg (F (φ k)) (s (φ k)) l (R k)
  let H := fun k => univ.filter fun i => τ < p k i
  have hc : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), (fun r => a (coord (msgStar N v ω l (R r)) i))
      =ᶠ[atTop] fun _ => a (coord (x ω) i) := by
    filter_upwards [hno,hlim] with ω hω hw
    intro i
    cases i with
    | none => exact high_eventual hw.fst_nhds hω.1
    | some j => exact high_eventual ((tendsto_pi_nhds.mp hw.snd_nhds) j) (hω.2 j)
  have hcard := hdiag a (fun _ => 0) (fun u _ => u) 1 zero_le_one
    (fun z => by unfold starAggregate a highIndicator; split <;> norm_num)
    (hc.mono fun _ hω => tendsto_const_nhds.congr' (hω none).symm)
  have hcard' : Tendsto (fun k => ((H k).card:ℝ)/n (φ k)) atTop (𝓝 P) := by
    apply hcard.congr
    intro k
    change rateAvg (fun i => a (p k i)) = _
    unfold rateAvg
    congr 1
    rw [← sum_boole]
    exact sum_congr rfl fun i _ => by simp [H,a,highIndicator]
  have hsol := hdiag a a Q 1 zero_le_one
    (fun z => by unfold starAggregate Q; split <;> norm_num) (by
      filter_upwards [hc] with ω hω
      apply tendsto_const_nhds.congr'
      have hneigh : ∀ᶠ r in atTop, ∀ j : Fin d,
          a (coord (msgStar N v ω l (R r)) (some j)) = a (coord (x ω) (some j)) :=
        eventually_all.mpr fun j => hω (some j)
      filter_upwards [hω none,hneigh] with k hk₀ hk
      unfold starAggregate
      change Q (a (coord (x ω) none)) (∑ j, a (coord (x ω) (some j))) =
        Q (a (coord (msgStar N v ω l (R k)) none))
          (∑ j, a (coord (msgStar N v ω l (R k)) (some j)))
      rw [hk₀,sum_congr rfl (fun j _ => hk j)])
  have hsolo : Tendsto (fun k => ((SoloHits (F (φ k)) (H k)).card:ℝ)/n (φ k)) atTop
      (𝓝 (∫ ω, if (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1
        then 1 else 0 ∂ν)) := by
    have heq (ω : V → Bool) : starAggregate a a Q (x ω) =
        (if (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1 then (1:ℝ) else 0) := by
      by_cases hi : τ < (x ω).1
      · simp [starAggregate,a,Q,highIndicator,hi,not_le.mpr hi]
      · simp [starAggregate,a,Q,highIndicator,hi,le_of_not_gt hi]
    simp_rw [heq] at hsol
    apply hsol.congr
    intro k
    unfold rateAvg
    congr 1
    rw [SoloHits,← sum_boole]
    apply sum_congr rfl
    intro i _
    change Q (a (p k i)) (Field.row (F (φ k)) (a ∘ p k) i) = _
    rw [show Field.row (F (φ k)) (a ∘ p k) i =
      (degreeInto (F (φ k)) (H k) i:ℝ) from row_high_count _ _ _ _]
    have hcast : ((degreeInto (F (φ k)) (H k) i:ℕ):ℝ) = 1 ↔
        degreeInto (F (φ k)) (H k) i = 1 := by exact_mod_cast Iff.rfl
    simp only [Q,hcast,SoloHits,mem_filter,mem_univ,true_and,H,a,highIndicator]
    split <;> simp_all
  have h'y : 0 < y d β := rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hφc := hφ.eventually he
  have hpos := hφ.eventually hn
  have hpop : P < 3*y d β/(d:ℝ) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by linarith only [hP,h'y,mul_comm P (d:ℝ)])
  have hh : ∀ᶠ k in atTop, 0.9*(d:ℝ)*(((H k).card:ℝ)/n (φ k)) ≤
      ((SoloHits (F (φ k)) (H k)).card:ℝ)/n (φ k) := by
    filter_upwards [hφc,hpos,hcard'.eventually (gt_mem_nhds hpop)] with k hk hnk hs
    have hsp : ((H k).card:ℝ) ≤ 3*(n (φ k):ℝ)*power d (-1-β/100) := by
      have hs₀ := (div_lt_iff₀ (Nat.cast_pos.mpr hnk)).mp (by exact hs)
      have he : power d (-1-β/100) = (y d β)/(d:ℝ) := by
        unfold power y
        rw [sub_eq_add_neg,add_comm,rpow_add (Nat.cast_pos.mpr hd),rpow_neg_one,div_eq_mul_inv]
        rfl
      apply hs₀.le.trans_eq
      rw [he]
      ring
    have h' := div_le_div_of_nonneg_right (hk (H k) hsp) (Nat.cast_nonneg (n (φ k)))
    simpa only [mul_div_assoc] using h'
  exact le_of_tendsto_of_tendsto (hcard'.const_mul (0.9*(d:ℝ))) hsolo hh

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_solo_mass
