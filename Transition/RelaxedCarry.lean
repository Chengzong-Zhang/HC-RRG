import Transition.RelaxedShort
namespace Transition.Relaxed
open Real P8Hardcore
noncomputable section
open Classical
variable {d n : ℕ} {C v t z : ℝ}

theorem cut_carry {A : Type} [Fintype A] {μ : A → ℝ} (hm : IsProbability μ)
    {R Q : A → A → Prop} (hr : ∀ X Y, R X Y → Q X Y)
    {T U : ℝ} (ht : T ≤ U) (hc : ThinCut μ Q U) : ThinCut μ R T := by
  obtain ⟨E,he,hs,h⟩ := hc
  refine ⟨E,he,hs,le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ht)) (by norm_num)) he.le))⟩
  unfold mass mean
  refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (hm.1 X)
  dsimp only
  by_cases hh : inner R E X
  · obtain ⟨h1,Y,h2,h3⟩ := hh
    rw [if_pos (show inner R E X from ⟨h1,Y,h2,h3⟩),
      if_pos (show inner Q E X from ⟨h1,Y,hr X Y h2,h3⟩)]
  · rw [if_neg hh]
    split <;> norm_num

theorem tv_carry {A : Type} [Fintype A] {μ : A → ℝ} {P : A → A → ℝ}
    (hk : IsKernel P) (hs : evolve P μ = μ) (X : A) {i j : ℕ} (hij : i ≤ j) :
    totalVariation ((evolve P)^[j] (pointMass X)) μ ≤
      totalVariation ((evolve P)^[i] (pointMass X)) μ := by
  have hh := tv_iterate_le hk ((evolve P)^[i] (pointMass X)) μ (j-i)
  rw [Function.iterate_fixed hs,← Function.iterate_add_apply,Nat.sub_add_cancel hij] at hh
  exact hh

theorem start_carry [NeZero n] (G : Graph n) (X : State G) (hz : 0 < z)
    (hb : Budget n d C v) (ht : v ≤ t)
    (h : 1-exp (-(1/320)*N n d*height d t) ≤
      distAt G z ⌈exp ((1/320)*N n d*height d t)⌉₊ X) :
    1-exp (-(1/320)*N n d*height d v) ≤
      distAt G z ⌈exp ((1/320)*N n d*height d v)⌉₊ X := by
  rw [Small.dist_bridge] at h ⊢
  obtain ⟨_,hk,_,hs⟩ := thermal G hz
  have hn := hb.hn
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.hv.le ht
      (by norm_num : (0:ℝ) ≤ 1.5)) (sqrt_nonneg (L d)))
      (by positivity : 0 ≤ (1/320:ℝ)*N n d)
  change (1/320:ℝ)*N n d*height d v ≤ (1/320:ℝ)*N n d*height d t at h1
  have hm : -(1/320:ℝ)*N n d*height d t ≤ -(1/320:ℝ)*N n d*height d v := by linarith only [h1]
  have hh := @tv_carry _ (Small.stateFintype G) _ _ hk hs X _ _ (Nat.ceil_mono (exp_le_exp.mpr h1))
  exact (sub_le_sub_left (exp_le_exp.mpr hm) 1).trans (h.trans hh)

theorem probability_law [NeZero n] (G : Graph n) (hz : 0 < z) :
    IsProbability (law G z) := by
  have h := (thermal G hz).1
  exact (congrArg (fun a => @IsProbability _ a (law G z))
    (Small.stateFintype_eq G)).mpr h
end
end Transition.Relaxed
