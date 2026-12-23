import P8Hardcore.BinomialMode
import Mathlib.Data.Nat.Choose.Multinomial

namespace Transition
noncomputable section
open Classical P8Hardcore Finset
variable {A : Type*}

def countMass (S : Finset A) (c : A → ℕ) : ℝ :=
  (Nat.multinomial S c:ℝ) * ∏ i ∈ S, ((c i:ℝ)/(∑ j ∈ S, c j))^(c i)

theorem countMass_zero (S : Finset A) (c : A → ℕ) (hz : ∑ i ∈ S, c i = 0) :
    countMass S c = 1 := by
  have hc (i : A) (hi : i ∈ S) : c i = 0 := by
    have hh := Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) hi
    omega
  have hprod : (∏ i ∈ S, Nat.factorial (c i)) = 1 := by
    rw [← Finset.prod_const_one (s:=S)]
    exact Finset.prod_congr rfl fun i hi => by simp [hc i hi]
  have hprod' : (∏ i ∈ S, ((c i:ℝ)/(∑ j ∈ S,c j))^(c i)) = 1 := by
    rw [← Finset.prod_const_one (s:=S)]
    exact Finset.prod_congr rfl fun i hi => by simp [hc i hi]
  rw [countMass,hprod']
  simp [Nat.multinomial,hz,hprod]

theorem countMass_insert (S : Finset A) (c : A → ℕ) (a : A) (ha : a ∉ S) :
    let t := ∑ i ∈ S, c i
    let n := c a+t
    countMass (insert a S) c = binomialMass n ((c a:ℝ)/n) (c a) * countMass S c := by
  dsimp only
  let t := ∑ i ∈ S,c i
  let k := c a
  let n := k+t
  have hsum : (∑ i ∈ insert a S, c i) = n := sum_insert ha
  have hE : n-k=t := Nat.add_sub_cancel_left _ _
  by_cases hn : n = 0
  · have hk : k=0 := by dsimp [n] at hn; omega
    have ht : t=0 := by dsimp [n] at hn; omega
    rw [countMass_zero (insert a S) c (hsum.trans hn),countMass_zero S c ht]
    change 1 = binomialMass n ((k:ℝ)/n) k * 1
    simp [hn,hk,binomialMass]
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn₁ : (n:ℝ) = k+t := Nat.cast_add _ _
  have hratio : 1-(k:ℝ)/n = (t:ℝ)/n := by field_simp; linarith only [hn₁]
  have hprod : (∏ i ∈ S, ((c i:ℝ)/n)^(c i)) =
      ((t:ℝ)/n)^t * ∏ i ∈ S, ((c i:ℝ)/t)^(c i) := by
    by_cases ht : t = 0
    · have hc (i) (hi : i ∈ S) : c i = 0 := by
        have hh := Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) hi
        change ∑ x ∈ S, c x = 0 at ht
        omega
      rw [ht,pow_zero,one_mul]
      exact Finset.prod_congr rfl fun i hi => by simp only [hc i hi,pow_zero]
    · have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
      have he (i) : (c i:ℝ)/n = ((t:ℝ)/n)*((c i:ℝ)/t) := by field_simp; ring
      simp only [he,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,t]
  unfold countMass
  rw [Nat.multinomial_insert ha,hsum,prod_insert ha,Nat.cast_mul]
  change ((n.choose k:ℕ):ℝ)*_ * ((k/n)^k * _) = binomialMass n (k/n) k * _
  rw [hprod,binomialMass,hratio,hE]
  ring

theorem countMass_ge (S : Finset A) (c : A → ℕ) :
    1/((∑ i ∈ S,c i : ℕ)+1:ℝ)^S.card ≤ countMass S c := by
  induction S using Finset.induction_on with
  | empty => simp [countMass]
  | @insert a S ha ih =>
    rw [countMass_insert _ _ _ ha,sum_insert ha,card_insert_of_not_mem ha]
    let t := ∑ i ∈ S,c i
    let n := c a+t
    have hta : (t:ℝ) ≤ n := Nat.cast_le.mpr (by dsimp [n]; omega)
    have hB := binomialMass_at_mean_ge (K:=c a) (n:=n) (by dsimp [n]; omega)
    have h₀ : 0 ≤ (1/((n:ℝ)+1)^S.card) := by positivity
    have ht₁ : (1/((n:ℝ)+1)^S.card) ≤ 1/((t:ℝ)+1)^S.card :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hta 1) _)
    have h := mul_le_mul hB (ht₁.trans ih) h₀
      ((show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity).trans hB)
    refine le_trans ?_ h
    change 1/((n:ℝ)+1)^(S.card+1) ≤ 1/((n:ℝ)+1)*(1/((n:ℝ)+1)^S.card)
    rw [pow_succ',one_div_mul_one_div]

end
end Transition
