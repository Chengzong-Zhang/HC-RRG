import Transition.SmallActivityGauge
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 550000

variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

omit [Fintype V] in
theorem legal_coord (F : Field G) : Legal G (coord G F) :=
  fun _ _ h => dif_neg h

omit [Fintype V] in
theorem recover {g : Field G} (hg : Legal G g) : coord G (liftField G g) = g := by
  funext i X
  by_cases h : Available G X i
  · exact realizes G g i X h
  · exact (legal_coord G _ i X h).trans (hg i X h).symm

theorem E_gradient (f : State G → ℝ) :
    E G u (birthGradient G f) = birthEnergy G u f := by
  unfold E birthEnergy
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : Available G X i <;> simp [birthGradient,hi]

theorem dual (hu : ∀ i, 0 < u i) (F : Field G) (f : State G → ℝ) :
    mean (hardCore G u) (fun X => f X * divField G u F X) =
      ∑ i, ∑ X, hardCore G u X * (u i * (birthGradient G f i X * coord G F i X)) := by
  simp only [mean,divField,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => site_dual G u hu (F i) f i

theorem gradient_diag (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    mean (hardCore G u) (fun X => f X * divField G u (fun _ => f) X) =
      birthEnergy G u f := by
  rw [dual G u hu,← E_gradient]
  simp only [E,coord,pow_two]

theorem mean_div_zero (hu : ∀ i, 0 < u i) (F : Field G) :
    mean (hardCore G u) (divField G u F) = 0 := by
  have h := dual G u hu F (fun _ => 1)
  have he (i : V) (X : State G) : birthGradient G (fun _ => 1) i X = 0 := by
    unfold birthGradient
    split <;> simp
  simpa only [one_mul,he,zero_mul,mul_zero,sum_const_zero] using h

omit [Fintype V] in
theorem grad_signs (σ : V → ℝ) (i : V) (X : State G) (hx : Available G X i) :
    birthGradient G (fun Y => ∑ j ∈ Y.val, σ j) i X = σ i := by
  simp only [birthGradient,dif_pos hx,insertState,sum_insert hx.1,add_sub_cancel_right]

theorem positive_div (hu : ∀ i, 0 < u i) {σ : V → ℝ} (hs : Signs G σ)
    {g : Field G} (hg : Legal G g) (hn : g ≠ 0) :
    divField G u (liftField G (gauge G σ g)) ≠ 0 := by
  obtain ⟨i,X,hi⟩ : ∃ i X, g i X ≠ 0 := by
    by_contra! hh
    exact hn (funext fun i => funext (hh i))
  have h (j : V) (Y : State G) :
      birthGradient G (fun Z => ∑ k ∈ Z.val, σ k) j Y *
        gauge G σ g j Y = |g j Y| := by
    by_cases ha : Available G Y j
    · rw [grad_signs G σ j Y ha,gauge,← mul_assoc,← pow_two,hs.1,one_mul]
    · simp [gauge,hg j Y ha]
  intro he
  have hd := dual G u hu (liftField G (gauge G σ g)) (fun Y => ∑ j ∈ Y.val, σ j)
  rw [recover G (gauge_legal G hg σ),he] at hd
  simp only [Pi.zero_apply,mul_zero,mean,sum_const_zero,h] at hd
  have hn' (j Y) : 0 ≤ hardCore G u Y * (u j * |g j Y|) :=
    mul_nonneg (hardCore_pos G u hu Y).le (mul_nonneg (hu j).le (abs_nonneg _))
  exact (mul_pos (hardCore_pos G u hu X) (mul_pos (hu i) (abs_pos.mpr hi))).not_le
    (((single_le_sum (fun Y _ => hn' i Y) (mem_univ X)).trans
      (single_le_sum (fun j _ => sum_nonneg fun Y _ => hn' j Y) (mem_univ i))).trans_eq hd.symm)

end
end Transition.Local
