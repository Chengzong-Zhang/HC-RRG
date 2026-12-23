import Transition.ExposureWeight
import Transition.PoolSize

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool)

def poolMarkRate (p : Pairing n d) : ℝ :=
  (d:ℝ)*(remaining S B p).card / Fintype.card (remainingPool S B σ p)

def insertionMean (p : Pairing n d) (β : ℝ) :=
  (1-(1-β)*poolMarkRate S B σ p)^d

def insertionSecond (p : Pairing n d) (β : ℝ) :=
  (1-(1-β^2)*poolMarkRate S B σ p)^d

def exposureTailBound (p : Pairing n d) (β η : ℝ) :=
  ((Fintype.card (remainingPool S B σ p):ℝ)+1) *
    Real.exp (-(candidateVertices S B σ p).card * η^2 *
      insertionMean S B σ p β ^ 2 / (2 * insertionSecond S B σ p β))

theorem poolMarkRate_le (hSB : Disjoint S B) (p : Pairing n d) (hd : 0 < d)
    (hm : S.card + 2*B.card < n) :
    poolMarkRate S B σ p ≤
      (remaining S B p).card / ((n:ℝ)-S.card-2*B.card) := by
  let M := Fintype.card (remainingPool S B σ p)
  let D := n-S.card-2*B.card
  have hD : 0 < D := by dsimp [D]; omega
  have hM : D*d ≤ M := (remainingPool_card_bounds S B σ p hSB).1
  have hR : ((D*d:ℕ):ℝ) ≤ M := Nat.cast_le.mpr hM
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hD' : (0:ℝ) < D := Nat.cast_pos.mpr hD
  rw [show (n:ℝ)-S.card-2*B.card = (D:ℝ) by
    dsimp [D]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]; norm_num]
  calc
    _ ≤ (d:ℝ)*(remaining S B p).card / (D*d) := by
      unfold poolMarkRate
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hD' hd')
        (by simpa only [Nat.cast_mul] using hR)
    _ = _ := by field_simp; ring

theorem exposureTailBound_coarse (hSB : Disjoint S B) (p : Pairing n d)
    {β η : ℝ} (hβ : 1-21/41 ≤ β) (hβ' : β ≤ 1)
    (hrate : poolMarkRate S B σ p ≤ 0.001)
    (hrate' : (d:ℝ)*poolMarkRate S B σ p ≤ 2.01*L d) :
    exposureTailBound S B σ p β η ≤
      ((n:ℝ)*d+1)*Real.exp (-(candidateVertices S B σ p).card*η^2/(2*Real.exp (0.53*L d))) := by
  let w := poolMarkRate S B σ p
  let k : ℝ := (candidateVertices S B σ p).card
  let m := insertionMean S B σ p β
  let m₂ := insertionSecond S B σ p β
  have hw : 0 ≤ w := by dsimp [w,poolMarkRate]; positivity
  have hwd := mul_le_mul_of_nonneg_right (show 1-β ≤ 1 by linarith) hw
  have hm : 0 < m := pow_pos (show 0 < 1-(1-β)*w by linarith) _
  have hwd' : (1-β^2)*w ≤ w := by
    nlinarith only [mul_nonneg (sq_nonneg β) hw]
  have hm₂ : 0 < m₂ := pow_pos (show 0 < 1-(1-β^2)*w by linarith) _
  have hrel := insertion_second_ratio d w (1-β) hw hrate
    (sub_nonneg.mpr hβ') (by linarith) hrate'
  have he : (2*(1-β)-(1-β)^2) = 1-β^2 := by ring
  rw [he,div_pow,pow_right_comm (1-(1-β)*w) 2] at hrel
  have h₂ : m₂ ≤ Real.exp (0.53*L d) * m^2 :=
    (div_le_iff₀ (sq_pos_of_pos hm)).mp hrel
  have hx : k*η^2/(2*Real.exp (0.53*L d)) ≤ k*η^2*m^2/(2*m₂) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*k*η^2 by dsimp [k]; positivity) using 1 <;> ring
  have hM : (Fintype.card (remainingPool S B σ p):ℝ) ≤ (n:ℝ)*d := by
    exact_mod_cast (remainingPool_card_bounds S B σ p hSB).2
  change ((Fintype.card (remainingPool S B σ p):ℝ)+1) *
    Real.exp (-k*η^2*m^2/(2*m₂)) ≤ ((n:ℝ)*d+1)* _
  apply mul_le_mul (add_le_add_right hM 1) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  change -k*η^2*m^2/(2*m₂) ≤ -k*η^2/(2*Real.exp (0.53*L d))
  simpa only [neg_div,neg_mul] using neg_le_neg hx

theorem insertionMean_lower (p : Pairing n d) {β η x : ℝ} (hβ : 0 ≤ β)
    (hβ' : β ≤ 1) (hrate : poolMarkRate S B σ p ≤ 0.001)
    (herr : (d:ℝ)*poolMarkRate S B σ p - x + 2*d*(poolMarkRate S B σ p)^2 ≤ η)
    (hgap : x ≤ (d:ℝ)*poolMarkRate S B σ p) :
    (1-η)*Real.exp (-(1-β)*x) ≤ insertionMean S B σ p β := by
  let w := poolMarkRate S B σ p
  let θ := 1-β
  have hw : 0 ≤ w := by dsimp [w,poolMarkRate]; positivity
  have hθ : θ ≤ 1 := by dsimp [θ]; linarith
  have hθw := mul_le_of_le_one_left hw hθ
  have hbase : 0 < 1-θ*w := by linarith only [hθw,hrate]
  have h := (insertion_mean_log_bounds hw hrate (sub_nonneg.mpr hβ') hθ).1
  have hd := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)
  have hθerr := mul_le_of_le_one_left (sub_nonneg.mpr hgap) hθ
  have hlog : -θ*x-η ≤ (d:ℝ)*Real.log (1-θ*w) := by
    change (d:ℝ)*w-x+2*d*w^2 ≤ η at herr
    change θ*((d:ℝ)*w-x) ≤ (d:ℝ)*w-x at hθerr
    change (d:ℝ)*(-θ*w-2*w^2) ≤ (d:ℝ)*Real.log (1-θ*w) at hd
    linarith only [hd,hθerr,herr]
  change (1-η)*Real.exp (-θ*x) ≤ (1-θ*w)^d
  calc
    _ ≤ Real.exp (-η)*Real.exp (-θ*x) := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (-η)]) (Real.exp_pos _).le
    _ = Real.exp (-θ*x-η) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      rw [← Real.exp_log hbase,← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hlog

theorem exposureTailBound_sharp (hSB : Disjoint S B) (p : Pairing n d)
    {β η R : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hrate : poolMarkRate S B σ p ≤ 0.001)
    (hR : (1-β)^2*((d:ℝ)*poolMarkRate S B σ p)+4*d*(poolMarkRate S B σ p)^2 ≤ R) :
    exposureTailBound S B σ p β η ≤
      ((n:ℝ)*d+1)*Real.exp (-(candidateVertices S B σ p).card*η^2/(2*Real.exp R)) := by
  let w := poolMarkRate S B σ p
  let k : ℝ := (candidateVertices S B σ p).card
  let m := insertionMean S B σ p β
  let m₂ := insertionSecond S B σ p β
  have hw : 0 ≤ w := by dsimp [w,poolMarkRate]; positivity
  have hwd := mul_le_of_le_one_left hw (show 1-β ≤ 1 by linarith)
  have hm : 0 < m := pow_pos (show 0 < 1-(1-β)*w by linarith only [hwd,hrate]) _
  have hwd' := mul_le_of_le_one_left hw (show 1-β^2 ≤ 1 by nlinarith)
  have hm₂ : 0 < m₂ := pow_pos (show 0 < 1-(1-β^2)*w by linarith only [hwd',hrate]) _
  have hrel := (insertion_second_ratio_sharp d hw hrate (sub_nonneg.mpr hβ')
    (show 1-β ≤ 1 by linarith)).trans (Real.exp_le_exp.mpr hR)
  rw [show (2*(1-β)-(1-β)^2) = 1-β^2 by ring,
    div_pow,pow_right_comm (1-(1-β)*w) 2] at hrel
  have h₂ : m₂ ≤ Real.exp R * m^2 := (div_le_iff₀ (sq_pos_of_pos hm)).mp hrel
  have hx : k*η^2/(2*Real.exp R) ≤ k*η^2*m^2/(2*m₂) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*k*η^2 by dsimp [k]; positivity) using 1 <;> ring
  have hM : (Fintype.card (remainingPool S B σ p):ℝ) ≤ (n:ℝ)*d := by
    exact_mod_cast (remainingPool_card_bounds S B σ p hSB).2
  change ((Fintype.card (remainingPool S B σ p):ℝ)+1) *
    Real.exp (-k*η^2*m^2/(2*m₂)) ≤ ((n:ℝ)*d+1)* _
  apply mul_le_mul (add_le_add_right hM 1) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  change -k*η^2*m^2/(2*m₂) ≤ -k*η^2/(2*Real.exp R)
  simpa only [neg_div,neg_mul] using neg_le_neg hx

theorem insertion_test_le_mean {η k m v e : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hv : 0 ≤ v) (he : 0 ≤ e)
    (hk : (1-η)^2*v ≤ k) (hm : (1-η)*e ≤ m) :
    (1-5*η)*v*e ≤ (1-η)*k*m := by
  have h₀ := sub_nonneg.mpr hη'
  have h₁ : (1-5*η) ≤ (1-η)^4 := by
    have h₂ := Real.add_one_le_exp (0:ℝ)
    have hh : 4*η^3 ≤ 4*η^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hη' (sq_nonneg η)]
    nlinarith only [hh,hη,pow_nonneg hη 4,sq_nonneg η]
  have hm' : 0 ≤ m := (mul_nonneg h₀ he).trans hm
  calc
    _ ≤ (1-η)^4*v*e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hv) he
    _ = (1-η)*((1-η)^2*v)*((1-η)*e) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hk h₀) hm
      (mul_nonneg h₀ he) (mul_nonneg h₀ ((by positivity : 0 ≤ (1-η)^2*v).trans hk))

set_option maxHeartbeats 1000000 in
theorem insertion_lower_tail (hSB : Disjoint S B) (p : Pairing n d)
    (hp : noInternalPairs S p) {β η a : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (ha : a ≤ (1-η)*(candidateVertices S B σ p).card * insertionMean S B σ p β) :
    (∑ q : ExposureAndIndependent S B σ p, if insertionSum S B σ q.val β ≤ a then
      (1:ℝ) else 0) / Fintype.card (ExposureAndIndependent S B σ p) ≤
        exposureTailBound S B σ p β η := by
  have ht := weighted_exposure_failure S B σ p hp hSB hβ hη
  dsimp only at ht
  simp only [exposure_insertion_sum S B σ p hSB, remaining_stubs_card S B σ p hSB,
    Nat.cast_mul] at ht
  refine le_trans ?_ ht
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro q _
  split_ifs with hq hq'
  · exact le_rfl
  · exact (hq' (hq.trans ha)).elim
  · exact zero_le_one
  · exact le_rfl

set_option maxHeartbeats 1200000 in
theorem weighted_bad_insertions (hSB : Disjoint S B) (good : Record n d → Prop)
    (level : Record n d → ℝ) {w β η ε : ℝ} (hw : 0 ≤ 1+w)
    (hβ : 0 < β) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hlevel : ∀ p : Pairing n d, noInternalPairs S p → good (observe S B σ p) →
      level (observe S B σ p) ≤
        (1-η)*(candidateVertices S B σ p).card * insertionMean S B σ p β)
    (hbound : ∀ p : Pairing n d, noInternalPairs S p → good (observe S B σ p) →
      exposureTailBound S B σ p β η ≤ ε) :
    let s := univ.filter (noInternalPairs S : Pairing n d → Prop)
    (∑ p ∈ s.filter (fun p => good (observe S B σ p) ∧
        insertionSum S B σ p β ≤ level (observe S B σ p)),
      (1+w)^(remaining S B p).card) ≤ ε * ∑ p ∈ s, (1+w)^(remaining S B p).card := by
  apply layer_fiber_weight S B σ good
    (fun p => insertionSum S B σ p β ≤ level (observe S B σ p)) hw hε
  intro p hp hg
  have h := (insertion_lower_tail S B σ hSB p hp hβ hη (hlevel p hp hg)).trans (hbound p hp hg)
  refine le_trans (le_of_eq ?_) h
  apply congrArg (fun x : ℝ => x / Fintype.card (ExposureAndIndependent S B σ p))
  exact sum_congr rfl fun q _ => by rw [q.property.1]

end
end Transition
