import Transition.GeometryVacancyFineNearEvent
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

open Band MeasureTheory
open scoped Topology

def Claim (d : ℕ) (E : ∀ n, Graph n → Prop) :=
  GraphSequenceProperty d E (fun T v ν l =>
    l ≤ exp (5*log (L d)/L d) → ∀ s, Scale d s →
      (¬TreeMarkovLaw T d ν l → 0.999 ≤ l ∧
        Profile d s (log l) (d*(ν {ω | ω v = true}).toReal)) ∧
      (∀ b₁, Turn d s b₁ → log l ≤ b₁-power d (-0.24) → TreeMarkovLaw T d ν l))

theorem rigidity (q : Degree d) (hs : Scale d s) (hlo : 0.999 ≤ l)
    (hr : Profile d s (log l) a) (hb : Turn d s b) (hc : log l ≤ b-power d (-0.24)) :
    False := by
  obtain ⟨x,hx,hx',hh,_⟩ := hr
  have hl : 0 < l := by linarith
  have h₀ : -0.1 ≤ log l-x := by
    have h₁ := log_le_sub_one_of_pos (inv_pos.mpr hl)
    rw [log_inv] at h₁
    have h₂ : l⁻¹ ≤ 1.01 := by rw [← one_div,div_le_iff₀ hl]; linarith
    linarith
  have h₁ : 0 < power d (-0.24) := rpow_pos_of_pos q.hp _
  have h₂ := critical_slope q.pos q.hL hs hb (by linarith only [hc,h₁]) hx h₀
  have h₃ := q.mono (by norm_num : (0.24:ℝ) ≤ 0.241)
  have h₄ := mul_le_mul_of_nonneg_left (show power d (-0.24) ≤ b-log l by linarith)
    (show 0 ≤ L d/3 by linarith [q.hl])
  linarith only [hh,h₂,h₃,h₄,mul_le_mul_of_nonneg_right q.hL h₁.le,h₁]

theorem empirical (q : Degree d) (r : Regime d) : Claim d (Event d) := by
  intro V _ T v ht hreg m F hg σ c ν hν ha l hlow hG hu s hs
  have hprof : ¬TreeMarkovLaw T d ν l → 0.999 ≤ l ∧
      Profile d s (log l) (d*(ν {ω | ω v = true}).toReal) := by
    intro hne
    obtain ⟨h₁,h₂,h₃,ψ,x,p,hψ,hp,_⟩ :=
      tree r ht hreg (hg.mono fun _ hk => hk.1) ha hlow hu hG hne
    have h₄ := hp.vanish.const_mul (d:ℝ)
    rw [mul_zero] at h₄
    have h₅ := Metric.tendsto_nhds.mp hp.mass (power d (-0.242)) (rpow_pos_of_pos q.hp _)
    obtain ⟨k,hk,hm,hh,ha'⟩ := ((hψ.eventually hg).and
      ((h₄.eventually (gt_mem_nhds zero_lt_one)).and (hp.high.and h₅))).exists
    have h₆ : (d:ℝ)/m (ψ k)*totalMismatch (F (ψ k)) l (p k) ≤ 1 := by
      refine le_trans (le_of_eq ?_) hm.le
      simp only [Function.comp_apply]
      ring
    rw [Real.dist_eq] at ha'
    exact ⟨h₁,approximate q hs hk (hp.localData k) h₁ h₂ h₃ hu hh h₆ ha'.le⟩
  refine ⟨hprof,fun b₁ hb hc => ?_⟩
  by_contra hne
  exact rigidity q hs (hprof hne).1 (hprof hne).2 hb hc

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.empirical
