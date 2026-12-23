import Transition.GeometryCritical
import Transition.GeometryExpandGraph
import Transition.SmallActivityWindow

namespace Transition.WeakSpectral
open Classical Finset Filter Real P8Hardcore
noncomputable section

def discrepancy (d : ℕ) := sqrt d + sqrt (4000*(d:ℝ)*L d*sqrt d)

def CutBound (d n : ℕ) (G : Graph n) :=
  ∀ S T : Finset (Fin n),
    |cutCount G S T-(S.card:ℝ)*T.card/N n d| ≤
      discrepancy d * sqrt ((S.card:ℝ)*T.card)

private theorem cut_trivial {d n : ℕ} {G : Graph n}
    (hreg : ∀ i, (G.neighborSet i).ncard ≤ d) (S T : Finset (Fin n)) :
    |cutCount G S T-(S.card:ℝ)*T.card/N n d| ≤ d*min (S.card:ℝ) T.card := by
  have hdegree := Small.bounded_degree G hreg
  have h1 : 0 ≤ cutCount G S T :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold adjacencyEntry; split <;> norm_num
  have h2 : cutCount G S T ≤ (d:ℝ)*S.card := by
    unfold cutCount
    calc
      _ ≤ ∑ _ ∈ S, (d:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        unfold adjacencyEntry
        simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (((card_le_card (filter_subset_filter (G.Adj i) (subset_univ T))).trans (hdegree i)))
      _ = _ := by simp [mul_comm]
  have h3 : cutCount G S T ≤ (d:ℝ)*T.card := by
    have he : cutCount G S T = cutCount G T S := by
      unfold cutCount
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
        unfold adjacencyEntry
        rw [G.adj_comm]
    rw [he]
    unfold cutCount
    calc
      _ ≤ ∑ _ ∈ T, (d:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        unfold adjacencyEntry
        simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (((card_le_card (filter_subset_filter (G.Adj i) (subset_univ S))).trans (hdegree i)))
      _ = _ := by simp [mul_comm]
  have hS : (S.card:ℝ) ≤ n := by exact_mod_cast ((card_le_univ S).trans_eq (Fintype.card_fin _))
  have hT : (T.card:ℝ) ≤ n := by exact_mod_cast ((card_le_univ T).trans_eq (Fintype.card_fin _))
  have hmean₀ : 0 ≤ (S.card:ℝ)*T.card/N n d := by unfold N; positivity
  have hN : (S.card:ℝ)*T.card/N n d = (d:ℝ)*(S.card/n)*T.card := by
    unfold N
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have hmeanT : (S.card:ℝ)*T.card/N n d ≤ d*T.card := by
    rw [hN]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg d) (div_le_one_of_le₀ hS (Nat.cast_nonneg n)))
      (Nat.cast_nonneg _)
  have hmeanS : (S.card:ℝ)*T.card/N n d ≤ d*S.card := by
    rw [hN,show (d:ℝ)*(S.card/n)*T.card = (d:ℝ)*(T.card/n)*S.card by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg d) (div_le_one_of_le₀ hT (Nat.cast_nonneg n)))
      (Nat.cast_nonneg _)
  have hc : cutCount G S T ≤ d*min (S.card:ℝ) T.card := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg d)]
    exact le_min h2 h3
  have hm : (S.card:ℝ)*T.card/N n d ≤ d*min (S.card:ℝ) T.card := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg d)]
    exact le_min hmeanS hmeanT
  exact abs_le.mpr ⟨by linarith only [h1,hm],by linarith only [hmean₀,hc]⟩

theorem cutBound_of_critical {n d : ℕ} {G : Graph n} (hd : 0 < d) (hL : 1 ≤ L d)
    (hreg : ∀ i, (G.neighborSet i).ncard ≤ d)
    (hcut : CriticalCut 1000 (1/sqrt d) d G) : CutBound d n G := by
  intro S T
  let a := (S.card:ℝ)
  let b := (T.card:ℝ)
  let M := a*b/N n d
  let D := |cutCount G S T-M|
  let z := D-M/sqrt d
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hs : 0 < sqrt d := sqrt_pos.mpr hd'
  have hM : 0 ≤ M := by unfold M N; positivity
  have hz₀ : z ≤ d*min a b :=
    (sub_le_self _ (div_nonneg hM hs.le)).trans (cut_trivial hreg S T)
  have hz₁ : z ≤ 1000*L d*sqrt d*(a+b) := by
    have h := hcut S T
    rw [one_div,inv_inv] at h
    unfold z D M
    simpa only [a,b,M,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
      (sub_le_iff_le_add.mpr (h.trans_eq (by ring)))
  have hab : min a b*(a+b) ≤ 2*(a*b) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h]
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr h)]
  have hz : z ≤ sqrt (4000*(d:ℝ)*L d*sqrt d)*sqrt (a*b) := by
    have hnon : 0 ≤ sqrt (4000*(d:ℝ)*L d*sqrt d)*sqrt (a*b) := by positivity
    by_cases h : z ≤ 0
    · exact h.trans hnon
    have hzpos : 0 ≤ z := (lt_of_not_ge h).le
    have hprod := mul_le_mul hz₀ hz₁ hzpos (by positivity : 0 ≤ (d:ℝ)*min a b)
    have hbound := mul_le_mul_of_nonneg_left hab
      (by positivity : 0 ≤ 1000*(d:ℝ)*L d*sqrt d)
    apply le_of_sq_le_sq _ hnon
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (mul_nonneg ha hb)]
    nlinarith only [hprod,hbound,mul_nonneg (by positivity : 0 ≤ 2000*(d:ℝ)*L d*sqrt d) (mul_nonneg ha hb)]
  have han : a ≤ n := by unfold a; exact_mod_cast ((card_le_univ S).trans_eq (Fintype.card_fin _))
  have hbn : b ≤ n := by unfold b; exact_mod_cast ((card_le_univ T).trans_eq (Fintype.card_fin _))
  have habn : sqrt (a*b) ≤ n :=
    (sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,by nlinarith only [mul_le_mul han hbn hb (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]⟩
  have hm : M/sqrt d ≤ sqrt d*sqrt (a*b) := by
    by_cases hn : n = 0
    · simp [M,N,hn]
      positivity
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have he : M/sqrt d = (sqrt d/n)*(a*b) := by
      unfold M N
      field_simp [hn'.ne',hd'.ne',hs.ne']
      have he' : (sqrt (d:ℝ))^2 = d := sq_sqrt hd'.le
      linear_combination -(a*b*(n:ℝ))*he'
    let r := sqrt (a*b)
    have hrr : r*r = a*b := mul_self_sqrt (mul_nonneg ha hb)
    have hrr' : r ≤ n := habn
    calc
      M/sqrt d = sqrt (d:ℝ)/n*(r*r) := he.trans (congrArg _ hrr.symm)
      _ = sqrt (d:ℝ)*r*(r/n) := by ring
      _ ≤ sqrt (d:ℝ)*r := mul_le_of_le_one_right (by unfold r; positivity)
        ((div_le_one hn').mpr hrr')
  unfold discrepancy
  change D ≤ _
  unfold z at hz
  rw [add_mul]
  linarith only [hm,hz]

theorem cutBound_whp {d : ℕ} (hd : 0 < d) (hL : 1 ≤ L d) :
    WithHighProbabilityDegree d (fun n G => (∀ i, (G.neighborSet i).ncard ≤ d) → CutBound d n G) := by
  have hdp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hds : 1 ≤ sqrt d := (le_sqrt zero_le_one hdp.le).mpr (by
    simpa only [one_pow] using (show (1:ℝ) ≤ d by exact_mod_cast hd))
  have h := critical_cut_whp hL hd (one_div_pos.mpr (zero_lt_one.trans_le hds))
    ((div_le_one (zero_lt_one.trans_le hds)).mpr hds)
  exact whp_pair h h (fun _ _ _ hc _ hr => cutBound_of_critical hd hL hr hc)

end
end Transition.WeakSpectral

#print axioms Transition.WeakSpectral.cutBound_whp
