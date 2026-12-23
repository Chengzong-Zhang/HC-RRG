import Transition.WeakSpectralDyadic
import Transition.GeometryScale

namespace Transition.WeakSpectral
open Classical Finset Filter Real P8Hardcore
open scoped Topology
noncomputable section

def radius (d : ℕ) : ℕ := ⌈(L d)^2⌉₊

def cost (d : ℕ) := 16*discrepancy d*(2*(radius d:ℝ)+1)+4*d/(2:ℝ)^(radius d)

def centered (G : Graph n) (d : ℕ) (i j : Fin n) :=
  adjacencyEntry G i j - (d:ℝ)/n

theorem graph_lower_bound {n d : ℕ} {G : Graph n} (hL : 1 ≤ L d)
    (hreg : ∀ i, (G.neighborSet i).ncard ≤ d) (h : CutBound d n G) (x : Fin n → ℝ) :
    -(cost d * ∑ i, (x i)^2) ≤ ∑ i, ∑ j, x i * adjacencyEntry G i j * x j := by
  have hα : 0 ≤ discrepancy d := by unfold discrepancy; positivity
  have hh : RectangleBound (centered G d) (discrepancy d) := by
    intro S T
    unfold centered
    simp only [sum_sub_distrib,cutCount,sum_const,nsmul_eq_mul]
    convert h S T using 3
    unfold N
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have hsym (i j : Fin n) : centered G d i j = centered G d j i := by
    unfold centered adjacencyEntry
    rw [G.adj_comm]
  have hrow (i : Fin n) : ∑ j, |centered G d i j| ≤ 2*(d:ℝ) := by
    have hc : (∑ j, adjacencyEntry G i j) ≤ d := by
      unfold adjacencyEntry
      simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast Small.bounded_degree G hreg i
    calc
      _ ≤ ∑ j : Fin n, (adjacencyEntry G i j + (d:ℝ)/n) := by
        refine sum_le_sum fun j _ => (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (by unfold adjacencyEntry; split <;> norm_num),abs_of_nonneg (by positivity)]
      _ ≤ 2*(d:ℝ) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
        by_cases hn : n = 0
        · subst n
          exact Fin.elim0 i
        have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rw [mul_div_cancel₀ _ hn']
        linarith only [hc]
  have ha := (abs_le.mp (quadratic_of_rectangles (centered G d) hα (by positivity) hh hsym hrow x (radius d))).1
  unfold centered at ha
  simp only [mul_sub,sub_mul,sum_sub_distrib] at ha
  have he : ∑ i, ∑ j, x i * ((d:ℝ)/n) * x j = ((d:ℝ)/n)*(∑ i, x i)^2 := by
    simp only [← mul_sum,← sum_mul]
    ring
  rw [he] at ha
  have hn : 0 ≤ ((d:ℝ)/n)*(∑ i, x i)^2 := by positivity
  unfold cost
  rw [show 2*(2*(d:ℝ)) = 4*d by ring] at ha
  linarith only [ha,hn]

/-- A lower adjacency bound on the true simple-regular graph model.
The coefficient is small enough when multiplied by L/d. -/
theorem graph_lower_whp {d : ℕ} (hd : 0 < d) (hL : 1 ≤ L d) :
    WithHighProbabilityDegree d (fun n G => (∀ i, (G.neighborSet i).ncard ≤ d) →
      ∀ x : Fin n → ℝ, -(cost d * ∑ i, (x i)^2) ≤ ∑ i, ∑ j, x i*adjacencyEntry G i j*x j) :=
  whp_pair (cutBound_whp hd hL) (cutBound_whp hd hL)
    (fun _ _ _ h _ hr x => graph_lower_bound hL hr (h hr) x)

theorem graph_lower_of_converging_moments {d : ℕ}
    (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (x : ∀ i, Fin (n i) → ℝ)
    (hG : ∀ᶠ i in atTop, ∀ y : Fin (n i) → ℝ,
      -(cost d * ∑ u, (y u)^2) ≤ ∑ u, ∑ v, y u*adjacencyEntry (G i) u v*y v)
    {e m : ℝ}
    (he : Tendsto (fun i => (∑ u, ∑ v, x i u*adjacencyEntry (G i) u v*x i v)/(n i:ℝ)) atTop (𝓝 e))
    (hm : Tendsto (fun i => (∑ u, (x i u)^2)/(n i:ℝ)) atTop (𝓝 m)) :
    -(cost d*m) ≤ e := by
  apply le_of_tendsto_of_tendsto (hm.const_mul (cost d)).neg he
  filter_upwards [hG] with i hi
  simpa only [neg_div,mul_div_assoc] using div_le_div_of_nonneg_right (hi (x i)) (Nat.cast_nonneg _)

private theorem discrepancy_bound (d : ℕ) (hd : 1 ≤ d) (hl : 1 ≤ L d) :
    discrepancy d ≤ (1+sqrt 4000)*(d:ℝ)^(0.75:ℝ)*L d := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : sqrt (d:ℝ) ≤ (d:ℝ)^(0.75:ℝ) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hL : sqrt (L d) ≤ L d := (sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [mul_nonneg (by positivity : 0 ≤ L d) (sub_nonneg.mpr hl)]⟩
  have he : sqrt (4000*(d:ℝ)*L d*sqrt d) = sqrt 4000*(d:ℝ)^(0.75:ℝ)*sqrt (L d) := by
    rw [show 4000*(d:ℝ)*L d*sqrt d = 4000*((d:ℝ)*sqrt d)*L d by ring,
      sqrt_mul (by positivity : 0 ≤ 4000*((d:ℝ)*sqrt d)),sqrt_mul (by norm_num : (0:ℝ) ≤ 4000),
      sqrt_eq_rpow (d:ℝ),mul_comm (d:ℝ) ((d:ℝ)^(1/2:ℝ)),← rpow_add_one hp.ne',
      sqrt_eq_rpow ((d:ℝ)^(1/2+1:ℝ)),← rpow_mul hp.le,
      show (1/2+1)*(1/2:ℝ) = 0.75 by norm_num]
  unfold discrepancy
  rw [he,add_mul,one_mul,add_mul]
  exact add_le_add (hs.trans (le_mul_of_one_le_right (by positivity) hl))
    (mul_le_mul_of_nonneg_left hL (by positivity))

theorem cost_times_log_div : Tendsto (fun d => cost d*L d/d) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun d : ℕ => (L d)^4/(d:ℝ)^(0.25:ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<0.25)).tendsto_div_nhds_zero
    have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun d : ℕ => log (d:ℝ)^(4:ℝ)/(d:ℝ)^(0.25:ℝ)) atTop (𝓝 0) at h'
    rw [show (fun d : ℕ => log (d:ℝ)^(4:ℝ)/(d:ℝ)^(0.25:ℝ)) =
        (fun d : ℕ => (L d)^4/(d:ℝ)^(0.25:ℝ)) by
      funext d
      unfold L
      exact congrArg (fun t : ℝ => t/(d:ℝ)^(0.25:ℝ)) (rpow_natCast (log (d:ℝ)) 4)] at h'
    exact h' 
  let C := 1+sqrt (4000:ℝ)
  have hlarge : ∀ᶠ d : ℕ in atTop, 1 ≤ L d := geom_log.eventually (eventually_ge_atTop 1)
  have hu : Tendsto (fun d => 80*C*((L d)^4/(d:ℝ)^(0.25:ℝ))+4*(1/L d)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hsmall.const_mul (80*C)).add (geom_inv.const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hlarge.mono fun d hl => by unfold cost discrepancy; positivity) ?_
  filter_upwards [hlarge,eventually_ge_atTop 1] with d hl hd
  have hdp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let r := radius d
  have hr : (r:ℝ) ≤ (L d)^2+1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have hr' : (L d)^2 ≤ r := Nat.le_ceil _
  have hr₁ : 2*(r:ℝ)+1 ≤ 5*(L d)^2 := by nlinarith only [hr,one_le_pow₀ hl (n := 2)]
  have hpow : (r:ℝ)+1 ≤ (2:ℝ)^r := by
    simpa only [mul_one,one_add_one_eq_two,add_comm (1:ℝ)] using
      one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) r
  have hnear : 16*discrepancy d*(2*(r:ℝ)+1)*L d/d ≤
      80*C*((L d)^4/(d:ℝ)^(0.25:ℝ)) := by
    have h₁ := discrepancy_bound d hd hl
    have h₂ : 16*discrepancy d*(2*(r:ℝ)+1) ≤
        16*(C*(d:ℝ)^(0.75:ℝ)*L d)*(5*(L d)^2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hr₁ (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) hdp.le).trans_eq ?_
    rw [show 16*(C*(d:ℝ)^(0.75:ℝ)*L d)*(5*(L d)^2)*L d/d =
      ((d:ℝ)^(0.75:ℝ)/d)*(80*C*(L d)^4) by ring,
      ← rpow_sub_one hdp.ne',
      show (0.75:ℝ)-1 = -0.25 by norm_num,rpow_neg hdp.le]
    ring
  have hfar : 4*d/(2:ℝ)^r*L d/d ≤ 4*(1/L d) := by
    rw [show 4*(d:ℝ)/(2:ℝ)^r*L d/d = 4*(L d/(2:ℝ)^r) by field_simp [hdp.ne']; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hr',hpow]
  unfold cost
  rw [add_mul,add_div]
  exact add_le_add hnear hfar

end
end Transition.WeakSpectral

#print axioms Transition.WeakSpectral.graph_lower_whp
#print axioms Transition.WeakSpectral.cost_times_log_div
