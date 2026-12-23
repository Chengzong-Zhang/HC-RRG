import Transition.GeometryVacancyFineNearHigh
import Transition.GeometryVacancyFineHitLemma
import Transition.GeometryVacancyFineCutEstimate
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


structure Scene (d : ℕ) (G : Graph n) (l s : ℝ) (H : Finset (Fin n)) (p : Fin n → ℝ) : Prop where
  q : Degree d
  hn : 0 < n
  scale : Scale d s
  e : Supersolution G l p
  hm : (d:ℝ)/n*totalMismatch G l p ≤ 1
  θlo : 0.4995 ≤ l/(1+l)
  θhi : l/(1+l) ≤ 0.5001
  hlo : 0.999 ≤ l
  hot : Close d s (l/(1+l)) p
  mass : L d-0.1 ≤ B d H p ∧ B d H p ≤ L d+2*log (L d)
  card : size d H ≤ L d^4
  covers : top p ⊆ H
  low : ∀ i ∉ H, p i ≤ power d (-0.245)
  tested : Hit.Claim d n G
  cut : Cut.Estimate d n G

namespace Scene
variable (W : Scene d G l s H p)
include W

theorem hN : 0 < N n d := div_pos (Nat.cast_pos.mpr W.hn) W.q.hp

theorem card_le : (H.card:ℝ) ≤ 2*N n d*L d^4 := by
  have h := (div_le_iff₀ W.hN).mp W.card
  linarith only [h,Nat.cast_nonneg (α:=ℝ) H.card]

theorem small : H.card < n := by
  have h := (W.q.size W.card_le).2.1
  exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [h,Nat.cast_pos (α:=ℝ) |>.mpr W.hn])

theorem nonempty : Nonempty (Outside H) := by
  unfold Outside
  rw [← Fintype.card_pos_iff,Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin]
  exact Nat.sub_pos_of_lt W.small

theorem htop : 1.9992*L d ≤ size d (top p) ∧ size d (top p) ≤ 3*L d :=
  ⟨by linarith only [W.hot.2.2.1,W.q.hl],(top_loss W.q W.scale W.hot).1⟩

theorem exceptional :
    ((univ.filter fun i => i ∉ top p ∧ (degreeInto G (top p) i:ℝ) < 0.36*L d).card:ℝ)
      ≤ L d^4*N n d := by
  have h := W.tested.1 (top p) W.htop.1 W.htop.2
  simpa only [Sparse.degree,adjacencyEntry,sum_boole,degreeInto] using h

theorem tests {Y : Finset (Fin n)} (hy : Y ⊆ top p) :
    Hit.Scores d G H Y (high (· ∈ H) p) := by
  have h₁ := (div_le_iff₀ W.hN).mp ((size_mono d hy).trans W.htop.2)
  have h₂ : (d:ℝ)*Y.card ≤ 3*L d*n := by
    exact ((mul_le_mul_of_nonneg_left h₁ W.q.hp.le).trans_eq (by unfold N; have := W.q.hp; field_simp))
  apply W.tested.2 H Y _ W.card_le (hy.trans W.covers) h₂ _ (fun _ h => if_neg h)
  · change _ ≤ B d H p
    linarith only [W.mass.1,W.q.hL]
  · change B d H p ≤ _
    linarith only [W.mass.2,W.q.loghi,W.q.hL]
  · intro i
    by_cases hi : i ∈ H
    · simp only [high,if_pos hi]
      exact ⟨(W.e.sites i).1.le,(W.e.sites i).2.trans (W.θhi.trans (by norm_num))⟩
    norm_num [high,hi]

end Scene
end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.Scene.tests
