import Transition.WeakSpectralGraph

namespace Transition.Table
open Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

private theorem vacancy_bound {d : ℕ} {l q δ : ℝ} (hd : 1 ≤ d) (hL : 2 ≤ L d)
    (hl : 0 < l) (hu : l ≤ 1.05) (hq : 0 < q) (hq' : q < 1)
    (he : l*(1-q)^d = q) (hδ : 0 < δ) (hd' : L d/d ≤ δ/(1+δ)) :
    d * l * (1-q)^(d-1) ≤ L d * (1+δ) := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hLp : 0 < L d := by linarith only [hL]
  have hq₁ : 0 < 1-q := sub_pos.mpr hq'
  have hqexp : q ≤ 1.05 * exp (-((d:ℝ)*q)) := by
    have h := pow_le_pow_left₀ hq₁.le (by linarith only [add_one_le_exp (-q)] :
      1-q ≤ exp (-q)) d
    rw [← exp_nat_mul, mul_neg] at h
    exact he.symm.le.trans (mul_le_mul hu h (by positivity) (by norm_num))
  have hupper : q ≤ L d/d := by
    by_contra! h
    have hqL := (div_lt_iff₀ hp).mp h
    have hE : exp (-((d:ℝ)*q)) ≤ exp (-(L d)) :=
      exp_le_exp.mpr (by linarith only [hqL])
    rw [exp_neg (L d),L,exp_log hp] at hE
    have hq₀ : q*d ≤ 1.05 := (le_div_iff₀ hp).mp <| by
      rw [div_eq_mul_inv]
      exact hqexp.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
    linarith only [hL,hqL,hq₀]
  have h₁ : 1 ≤ (1+δ)*(1-q) := by
    linarith only [(le_div_iff₀ (by positivity)).mp (hupper.trans hd')]
  have h₂ : (d:ℝ)*l*(1-q)^(d-1)*(1-q) = (d:ℝ)*q := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hd,mul_assoc,he]
  apply le_of_mul_le_mul_right _ hq₁
  rw [h₂,mul_assoc (L d)]
  exact (mul_comm _ _).le.trans (((le_div_iff₀ hp).mp hupper).trans
    (le_mul_of_one_le_right hLp.le h₁))

private theorem small_cost {l a L r ε d δ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hl' : l < 1/L^2) (hr : r = 4)
    (h : d*l*a ≤ L*(1+δ)) (hδ : 0 < δ)
    (h₁ : 4*(1/L)^2 ≤ ε) (h₂ : 2*sqrt (4*(1+δ)*(1/L)) ≤ ε) :
    l*r ≤ ε ∧ 2*l*sqrt (d*a*r) ≤ 2*sqrt l+ε := by
  subst r
  refine ⟨?_,?_⟩
  · rw [mul_comm,div_pow,one_pow] at h₁
    exact (mul_le_mul_of_nonneg_right hl'.le (by norm_num : (0:ℝ)≤4)).trans h₁
  have hs : l^2*(d*a*4) ≤ 4*(1+δ)*(1/L) := calc
    _ = l*(d*l*a)*4 := by ring
    _ ≤ (1/L^2)*(L*(1+δ))*4 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact (mul_le_mul_of_nonneg_left h hl.le).trans
        (mul_le_mul_of_nonneg_right hl'.le (by positivity))
    _ = _ := by field_simp; ring
  rw [show 2*l*sqrt (d*a*4) = 2*sqrt (l^2*(d*a*4)) by rw [sqrt_mul (sq_nonneg _),sqrt_sq hl.le,mul_assoc]]
  exact ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (by norm_num : (0:ℝ) ≤ 2)).trans
    h₂).trans (le_add_of_nonneg_left (by positivity))

private theorem large_cost {l a L r ε d δ : ℝ} (hl : 0 < l) (hu : l ≤ 1.05)
    (hL : 0 < L) (hr : r = (1+δ)/L)
    (h : d*l*a ≤ L*(1+δ)) (hδ : 0 < δ) (hδε : 4*δ ≤ ε)
    (h₁ : 1.05*(1+δ)*(1/L) ≤ ε) :
    l*r ≤ ε ∧ 2*l*sqrt (d*a*r) ≤ 2*sqrt l+ε := by
  subst r
  refine ⟨(mul_le_mul_of_nonneg_right hu (by positivity)).trans (le_trans (le_of_eq (by ring)) h₁),?_⟩
  have hs : l^2*(d*a*((1+δ)/L)) ≤ l*(1+δ)^2 := calc
    _ = l*(d*l*a)*((1+δ)/L) := by ring
    _ ≤ l*(L*(1+δ))*((1+δ)/L) := by gcongr
    _ = _ := by field_simp; ring
  have hs' : sqrt l ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  calc
    _ = 2 * sqrt (l^2*(d*a*((1+δ)/L))) := by rw [sqrt_mul (sq_nonneg _),sqrt_sq hl.le,mul_assoc]
    _ ≤ 2 * sqrt (l*(1+δ)^2) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (by norm_num)
    _ ≤ _ := by
      rw [sqrt_mul hl.le,sqrt_sq (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hs' hδ.le,hδε]

theorem cost_bounds (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ d : ℕ in atTop, ∀ l q : ℝ, 0 < l → l ≤ 1.05 → 0 < q → q < 1 → l*(1-q)^d=q →
      let r := if l < 1/(Real.log d)^2 then 4 else (1+δ)/Real.log d
      let a := (1-q)^(d-1)
      WeakSpectral.cost d*l*a ≤ ε ∧ l*r ≤ ε ∧
        2*l*Real.sqrt (d*a*r) ≤ 2*Real.sqrt l+ε := by
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  have h₁ : Tendsto (fun d => 4*(1/L d)^2) atTop (𝓝 0) := by
    simpa using (geom_inv.pow 2).const_mul (4:ℝ)
  have h₂ : Tendsto (fun d => 2*sqrt (4*(1+δ)*(1/L d))) atTop (𝓝 0) := by
    simpa using (geom_inv.const_mul (4*(1+δ))).sqrt.const_mul (2:ℝ)
  have h₃ : Tendsto (fun d => 1.05*(1+δ)*(1/L d)) atTop (𝓝 0) := by
    simpa using geom_inv.const_mul (1.05*(1+δ))
  have h₄ : Tendsto (fun d => WeakSpectral.cost d*L d/d*(1+δ)) atTop (𝓝 0) := by
    simpa using WeakSpectral.cost_times_log_div.mul_const (1+δ)
  have h₅ : Tendsto (fun d : ℕ => L d/d) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually (ge_mem_nhds hε),h₂.eventually (ge_mem_nhds hε),
    h₃.eventually (ge_mem_nhds hε),h₄.eventually (ge_mem_nhds hε),
    h₅.eventually (ge_mem_nhds (by positivity : 0 < δ/(1+δ))),
    eventually_ge_atTop 1,geom_log.eventually (eventually_ge_atTop 2)] with d he₁ he₂ he₃ he₄ he₅ hd hL
  intro l q hl hu hq hq' he
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hLp : 0 < L d := by linarith only [hL]
  have h := vacancy_bound hd hL hl hu hq hq' he hδ he₅
  have hc : 0 ≤ WeakSpectral.cost d := by unfold WeakSpectral.cost WeakSpectral.discrepancy; positivity
  dsimp only
  constructor
  · refine le_trans ?_ he₄
    calc
      _ = WeakSpectral.cost d/d*((d:ℝ)*l*(1-q)^(d-1)) := by field_simp; ring
      _ ≤ WeakSpectral.cost d/d*(L d*(1+δ)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  split
  · rename_i hh
    exact small_cost hl hLp hh rfl h hδ he₁ he₂
  exact large_cost hl hu hLp rfl h hδ (by unfold δ; linarith) he₃

end
end Transition.Table


#print axioms Transition.Table.cost_bounds
