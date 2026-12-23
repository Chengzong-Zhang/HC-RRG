import Transition.SmallActivityForest

namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

def lap (f : State G → ℝ) := divField G u (fun _ => f)

theorem lap_affine (f g : State G → ℝ) (t : ℝ) :
    lap G u (fun X => f X + t*g X) = fun X => lap G u f X + t*lap G u g X :=
  div_vary G u (fun _ => f) g t

theorem lap_zero : lap G u 0 = 0 := by
  funext X
  unfold lap divField
  apply sum_eq_zero
  intro i _
  by_cases h : Available G X i <;> simp [siteRate,birthGradient,h]

def invertibleLap : (State G → ℝ) →ₗ[ℝ] (State G → ℝ) where
  toFun f X := lap G u f X + mean (hardCore G u) f
  map_add' f g := by
    have h : lap G u (f+g) = lap G u f + lap G u g := by
      simpa using lap_affine G u f g 1
    funext X
    simp only [h,Pi.add_apply,mean,mul_add,sum_add_distrib]
    ring
  map_smul' t f := by
    have h : lap G u (t • f) = t • lap G u f := by
      have h := lap_affine G u 0 f t
      rw [lap_zero] at h
      simpa using h
    funext X
    simp only [h,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mean,
      mul_left_comm (hardCore G u _) t,← mul_sum]
    ring

theorem invertibleLap_mean (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    mean (hardCore G u) (invertibleLap G u f) = mean (hardCore G u) f := by
  let μ := hardCore G u
  change (∑ X, μ X * (lap G u f X + mean μ f)) = _
  have h : ∑ X, μ X * lap G u f X = 0 := mean_div_zero G u hu _
  simp only [mul_add,sum_add_distrib,← sum_mul,h,zero_add,
    show ∑ X, μ X = 1 from hardCore_sum G _ (fun i => (hu i).le),one_mul]
  rfl

theorem lap_solve (hu : ∀ i, 0 < u i) (w : State G → ℝ) (hw : mean (hardCore G u) w = 0) :
    ∃ f, lap G u f = w := by
  let A := invertibleLap G u
  have hzero (f) (hf : A f = 0) : f = 0 := by
    have hm : mean (hardCore G u) f = 0 := by
      rw [← invertibleLap_mean G u hu]
      change mean _ (A f) = _
      simp [hf,mean]
    have hg : divField G u (fun _ => f) = 0 := by
      funext X
      have h : lap G u f X + mean (hardCore G u) f = 0 := congrFun hf X
      rwa [hm,add_zero] at h
    have he := gradient_diag G u hu f
    rw [hg] at he
    have hE : birthEnergy G u f = 0 := by rw [← he]; simp [mean]
    have hc := birthEnergy_eq_zero_constant G u hu f hE
    have hval : mean (hardCore G u) f = f (emptyState G) := by
      conv_lhs => rw [hc]
      simp only [mean,← sum_mul,hardCore_sum G u (fun i => (hu i).le),one_mul]
    exact hc.trans (funext fun _ => hval.symm.trans hm)
  have hinj : Function.Injective A := by
    intro f g h
    exact sub_eq_zero.mp (hzero (f-g) (by rw [map_sub,h,sub_self]))
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective.mp hinj) w
  have hm := invertibleLap_mean G u hu f
  change mean _ (A f) = _ at hm
  rw [hf,hw] at hm
  refine ⟨f,funext fun X => ?_⟩
  have h : lap G u f X + mean (hardCore G u) f = w X := congrFun hf X
  rwa [← hm,add_zero] at h

def curl (g : Field G) := fieldSum G u (curlTerm G u (liftField G g))

def Projectable (B : ℝ) : Prop :=
  ∀ g : Field G, Legal G g → ∃ f : State G → ℝ,
    E G u (g - birthGradient G f) ≤ B * curl G u g

theorem project_of_coercive (hu : ∀ i, 0 < u i) {γ : ℝ} (hγ : 0 < γ)
    (hh : ∀ g : Field G, Legal G g → γ * E G u g ≤ K G u g) :
    Projectable G u (1/γ) := by
  intro g hg
  let F := liftField G g
  obtain ⟨f,hf⟩ := lap_solve G u hu _ (mean_div_zero G u hu F)
  let A := vary G F f (-1)
  have hd : divField G u A = 0 := by
    unfold A
    rw [div_vary]
    change (fun X => divField G u F X + -1 * lap G u f X) = 0
    rw [hf]
    ext X
    simp
  have ha : coord G A = g - birthGradient G f := by
    rw [show A = vary G F f (-1) by rfl,coord_vary]
    have hF : coord G F = g := recover G hg
    rw [hF]
    funext i X
    simp [sub_eq_add_neg]
  have h := hh _ (legal_coord G A)
  unfold K at h
  rw [coord_energy,hodge G u hu,hd,show normSq (hardCore G u) 0 = 0 by simp [normSq,mean],
    zero_add,ha] at h
  unfold A at h
  rw [curl_vary] at h
  refine ⟨f,?_⟩
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hγ,mul_comm]
  exact h

theorem coercive_of_project (hu : ∀ i, 0 < u i) {γ B : ℝ} (hb : 0 < B)
    (hp : ∀ f, γ * variance (hardCore G u) f ≤ birthEnergy G u f)
    (hpj : Projectable G u B) (g : Field G) (hg : Legal G g) :
    min γ (1/B) * E G u g ≤ K G u g := by
  by_cases he : g = 0
  · rw [he,show (0 : Field G) = (0:ℝ) • g by rw [zero_smul],scale_E,scale_K]
    norm_num
  obtain ⟨r,k,hk,hne,hkr,hmin⟩ := attained G u hu hg he
  let F := liftField G k
  let f := divField G u F
  have hF : coord G F = k := recover G hk
  have hbest : K G u (coord G F) = r * E G u (coord G F) := by rwa [hF]
  have hr : min γ (1/B) ≤ r := by
    by_cases h0 : f = 0
    · obtain ⟨w,hw⟩ := hpj k hk
      have hv := E_vary G u hu F w (-1)
      have heq : coord G (vary G F w (-1)) = k - birthGradient G w := by
        rw [coord_vary,hF]
        funext i X
        simp [sub_eq_add_neg]
      change divField G u F = 0 at h0
      rw [heq,hF,h0] at hv
      simp only [Pi.zero_apply,mul_zero,mean,sum_const_zero,zero_add,add_zero] at hv
      have hK : K G u k = curl G u k := by
        conv_lhs => rw [← hF,K,coord_energy,hodge G u hu,h0]
        simp only [normSq,mean,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
          mul_zero,sum_const_zero,zero_add]
        rfl
      rw [← hK,hkr] at hw
      refine (min_le_right _ _).trans ?_
      apply (div_le_iff₀ hb).mpr
      apply le_of_mul_le_mul_right _ (E_pos G u hu hne)
      linarith only [hv,hw,birthEnergy_nonneg G u hu w]
    · have hstat := gradient_equation G u hu F r hbest hmin
      have hm0 : mean (hardCore G u) f = 0 := mean_div_zero G u hu F
      obtain ⟨X,hX⟩ : ∃ X, f X ≠ 0 := by
        by_contra! h
        exact h0 (funext h)
      have hm : 0 < normSq (hardCore G u) f :=
        (mul_pos (hardCore_pos G u hu X) (sq_pos_of_ne_zero hX)).trans_le
          (single_le_sum (f:=fun Y => hardCore G u Y * f Y ^ 2)
            (fun Y _ => mul_nonneg (hardCore_pos G u hu Y).le (sq_nonneg _)) (mem_univ X))
      have hv : variance (hardCore G u) f = normSq (hardCore G u) f := by
        simp only [variance,hm0,sub_zero,normSq]
      have hl := hp f
      rw [hv] at hl
      exact (min_le_left _ _).trans (le_of_mul_le_mul_right (hl.trans_eq hstat) hm)
  exact (mul_le_mul_of_nonneg_right hr (E_pos G u hu he).le).trans (hmin _ hg)

end
end Transition.Local
