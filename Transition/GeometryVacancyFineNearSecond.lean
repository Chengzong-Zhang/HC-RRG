import Transition.GeometryVacancyFineNearLevels
import Transition.GeometryVacancyFineNearSets
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {c f : ℝ}

def Second (d : ℕ) (s θ a b c f : ℝ) (p : Fin n → ℝ) :=
  let z := max 0 (s-size d (strong p))
  let z' := max 0 (s-size d (top p))
  let H := level f p
  0.35*size d (band 0.00001 0.35 p) ≤ 0.468*z+power d (-0.241) ∧
  0.00001*size d (band a 0.00001 p)+a*size d (band b a p)+b*size d (band c b p)+
    c*size d (band f c p) ≤ 0.0001*z'+7*power d (-0.241) ∧
  size d H ≤ L d^4 ∧
  B d H p ≤ B d (strong p) p+0.468*z+0.0001*z'+8*power d (-0.241) ∧
  B d H p ≤ θ*s-0.5*deficit d θ p-0.02*z+9*power d (-0.241)

theorem size_nn (d : ℕ) (S : Finset (Fin n)) : 0 ≤ size d S := by
  unfold size N; positivity

theorem tail_loss (q : Degree d) (h : Levels d a b c f) (hs : Scale d s)
    (e : Supersolution G l p) (hθ : l/(1+l) ≤ 0.5001)
    (h₀ : Close d s (l/(1+l)) p) (hg : Rate.Event d n G) :
    let z := max 0 (s-size d (strong p))
    let z' := max 0 (s-size d (top p))
    0.35*size d (band 0.00001 0.35 p) ≤ 0.468*z+power d (-0.241) ∧
    0.00001*size d (band a 0.00001 p)+a*size d (band b a p)+b*size d (band c b p)+
      c*size d (band f c p) ≤ 0.0001*z'+7*power d (-0.241) := by
  intro z z'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.bounds q hs e hθ h₀ hg
  have hu : 0 ≤ power d (-0.241) := rpow_nonneg q.hp.le _
  have hz : 0 ≤ z := le_max_left _ _
  have hz' : 0 ≤ z' := le_max_left _ _
  have ha := charge q h.ha (by norm_num) (ζ:=0.136) (by norm_num) (size_nn _ _) hz' (k:=17) (by norm_num) h₃
  have hb := charge q h.hb (by norm_num) (ζ:=0.061) (by norm_num) (size_nn _ _) hz' (k:=56) (by norm_num) h₄
  have hc := charge q h.hc (by norm_num) (ζ:=0.016) (by norm_num) (size_nn _ _) hz' (k:=84) (by norm_num) h₅
  unfold z z' at *
  exact ⟨by linarith only [h₁,hz,hu],by linarith only [h₂,hz',ha,hb,hc,hu]⟩

theorem count_high (q : Degree d) (h : Levels d a b c f) (hs : Scale d s)
    (e : Supersolution G l p) (hθ : l/(1+l) ≤ 0.5001)
    (h₀ : Close d s (l/(1+l)) p) (hg : Rate.Event d n G) :
    size d (level f p) ≤ L d^4 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.bounds q hs e hθ h₀ hg
  obtain ⟨ha,hb,hc,hf⟩ := h.order q
  have ht : size d (strong p) ≤ 3*L d := by
    linarith only [h₀.2.1,(scale_sandwich q.pos q.hL hs).2.1,q.hl,
      (div_le_one q.hp).mpr q.one]
  obtain ⟨_,hz,hz'⟩ := top_loss q hs h₀
  have hw : 1000*L d ≤ L d^4 := by
    linarith only [pow_le_pow_right₀ q.hl (by decide : 2 ≤ 4),
      mul_le_mul_of_nonneg_left q.hL (zero_le_one.trans q.hl),q.hl]
  have hD (x : ℝ) (hx : 0 ≤ x) : power d (-x) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos q.one (by linarith)
  unfold band at h₁ h₂ h₃ h₄ h₅
  change size d (level 0.35 p) ≤ _ at ht
  linarith only [ht,h₁,h₂,h₃,h₄,h₅,hz,hz',hw,q.hL,
    level_size d p (by norm_num : (0.00001:ℝ) ≤ 0.35),
    level_size d p ha,level_size d p hb,level_size d p hc,level_size d p hf,
    hD 0.241 (by norm_num),hD 0.136 (by norm_num),hD 0.061 (by norm_num),hD 0.016 (by norm_num)]

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.tail_loss
#print axioms Transition.Field.Fine.Refined.count_high
