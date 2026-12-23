import Transition.GeometryVacancyFieldProjectMoments
import Transition.GeometryVacancyFieldSuperProfile
import Transition.GeometryVacancyFieldStability
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def coeff (d : ℕ) (κ : ℝ) := (200*L d + d)*(2+2*d/κ)+2

def Robust (d n : ℕ) (G : Graph n) :=
  let c := jointKappa 1000/10
  ∀ s : ℝ, Scale d s → ∀ l : ℝ, ∀ p : Fin n → ℝ, LocalData G l p →
  ∀ κ : ℝ, 0 < κ → (∀ i j, G.Adj i j → κ ≤ 1-p i-p j) →
  ∀ q : ℝ, Reference d l q →
    (∑ i, (p i-q)^2) ≤ coeff d κ * totalMismatch G l p ∨
      ∃ x ∈ Set.Ioc (0:ℝ) 0.15, -0.1 ≤ log l-x ∧
        slope d s x (log l) ≤ power d (-2*c) ∧
        |Vacancy.mass d p-(L d+log l-log x)| ≤ power d (-2*c)+(d:ℝ)/n*totalMismatch G l p

theorem robust (hd : 0 < d) (hL : 1 ≤ L d) (hn : d < n)
    (hr : ∀ i, (G.neighborSet i).ncard = d)
    (h₁ : Supersolution.Dichotomy 1000 d n G)
    (h₂ : Stable d n G) : Robust d n G := by
  intro s hs l p e κ hκ hgap q hq
  let β := jointSmall 1000/10000
  let r := project G l p
  let H := univ.filter fun i => power d (-β) < r i
  have hin (i) (hi : i ∈ H) : power d (-β)/2 ≤ r i := by
    linarith only [(mem_filter.mp hi).2,(e.projection i).1]
  have hout (i) (hi : i ∉ H) : r i ≤ power d (-β) :=
    not_lt.mp fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ht : 0 ≤ totalMismatch G l p := sum_nonneg fun _ _ => abs_nonneg _
  have hu : totalMismatch G l r ≤ (2+2*d/κ)*totalMismatch G l p := project_error e hr hκ hgap
  have hpos : 0 ≤ L d := by linarith
  have h₃ : 0 ≤ (2+(2:ℝ)*d/κ)*totalMismatch G l p := by positivity
  by_cases hm : (d:ℝ)/n*totalMismatch G l r ≤ 1
  · rcases h₁ s hs l r e.projected hm H hin hout with hH|⟨x,hx,hb,hg,hx'⟩
    · left
      have h := (h₂ l r e.projected.toLocalData q hq H hin hout hH hm).2
      have hp := e.project_square hq
      change (∑ i, (p i-q)^2) ≤ (∑ i, (r i-q)^2)+2*totalMismatch G l p at hp
      unfold coeff
      linarith only [h,hp,mul_le_mul_of_nonneg_left hu hpos,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) h₃]
    · right
      refine ⟨x,hx,hb,hg,?_⟩
      have hh : |Vacancy.mass d p-Vacancy.mass d r| ≤ (d:ℝ)/n*totalMismatch G l p :=
        e.project_mass d
      exact (abs_sub_le _ (Vacancy.mass d r) _).trans ((add_le_add hh hx').trans_eq (add_comm _ _))
  left
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hd.trans hn)
  have hh := lt_of_not_ge hm
  rw [div_mul_eq_mul_div,one_lt_div hn'] at hh
  have h₄ : (∑ i, (p i-q)^2) ≤ (n:ℝ) := by
    refine (sum_le_sum (s:=univ) (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
    intro i _
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hq.2.1,(e.sites i).1],by linarith [hq.1,(e.range i).2]⟩)
  unfold coeff
  linarith only [hh,h₄,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) d),ht,mul_nonneg hpos h₃]

theorem robust_whp : ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (Robust d) := by
  filter_upwards [large_degree,Supersolution.dichotomy_whp (le_refl (1000:ℝ)),stable_whp]
    with d hd h₁ h₂
  intro ε hε
  obtain ⟨m,hm⟩ := joint_event h₁ h₂ ε hε
  refine ⟨m,fun n hn hn' hdn => (hm n hn hn' hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card (fun G hG => ?_)
  simp only [mem_filter,mem_univ,true_and] at hG ⊢
  exact robust hd.1 (by linarith [hd.2]) hdn G.property hG.1.1 hG.2
end
end Transition.Field
#print axioms Transition.Field.robust_whp
