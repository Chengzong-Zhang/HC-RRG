import Transition.GeometryVacancyFieldSoloCut
import Transition.GeometryVacancyFieldSoloBudget
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ} {u v : Fin n → ℝ}

theorem solo_concentration (w : Wide d β) (hn : 0 < n)
    (hr : ∀ i, (G.neighborSet i).ncard = d)
    (hc : CriticalCut 1000 (gamma d β) d G)
    (hH : (H.card:ℝ) ≤ 2*(y d β*N n d))
    (U : Finset (Fin n)) (hU : 0.9*d*H.card ≤ (U.card:ℝ))
    (hp : 0 ≤ p₀) (hp' : d*p₀ ≤ 2*L d)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ |u i|+2*p₀)
    (hu : ∀ i, |u i| ≤ 2*v i) (hv' : ∀ i, v i ≤ 2*power d (-β))
    (hE : ∑ i, u i^2/v i ≤ 100*L d*H.card) :
    ∑ i ∈ U, |row G u i| ≤ soloError d β*U.card := by
  have r := w.toReady
  have hd := r.hp
  have hN : 0 < N n d := by unfold N; positivity
  have hL : 0 < L d := by linarith [r.hL]
  have hτ : 0 < ratio d β := rpow_pos_of_pos hd _
  have hγ : 0 < gamma d β := rpow_pos_of_pos hd _
  have hγ' : gamma d β ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by linarith [r.pos])
  have hK : 0 < 4*power d (-β) := mul_pos (by norm_num) (rpow_pos_of_pos hd _)
  have hf : 0 ≤ cost d β := by unfold cost power; positivity
  let q := trim (ratio d β) p₀ u
  have hq (i) : 0 ≤ q i ∧ q i ≤ 4*power d (-β) := by
    unfold q trim
    split
    · exact ⟨abs_nonneg _,by linarith only [hu i,hv' i]⟩
    · exact ⟨le_rfl,hK.le⟩
  have hh : ∑ i, q i ≤ cost d β*H.card := by
    refine (trim_energy hτ hp hv hu).trans ?_
    refine (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1+2/ratio d β)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost_bound r) (Nat.cast_nonneg _)
  have h₁ : (∑ i, q i)/N n d ≤ 2*y d β*cost d β :=
    (div_le_iff₀ hN).mpr (by linarith only [hh,mul_le_mul_of_nonneg_left hH hf])
  have h₂ : ∑ i, q i ≤ (2*cost d β/d)*U.card := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have hs : (H.card:ℝ)*d ≤ 2*U.card := by linarith only [hU,Nat.cast_nonneg (α:=ℝ) U.card]
    linarith only [mul_le_mul_of_nonneg_right hh hd.le,mul_le_mul_of_nonneg_left hs hf]
  have h₃ : (1+gamma d β)*(U.card:ℝ)*(∑ i, q i)/N n d ≤
      4*y d β*cost d β*U.card := by
    rw [mul_div_assoc]
    have h₀ : 0 ≤ (∑ i, q i)/N n d := div_nonneg (sum_nonneg fun i _ => (hq i).1) hN.le
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) U.card),
      mul_le_mul_of_nonneg_right hγ' (mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) h₀)]
  have h₄ := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 1000*L d*(gamma d β)⁻¹)
  refine (trim_row hr hτ.le hp u U).trans ?_
  have hcard := Nat.cast_nonneg (α:=ℝ) U.card
  change (U.card:ℝ)*(d*(ratio d β*p₀)) + ∑ i ∈ U, row G q i ≤ _
  linarith only [marked_cut hc U hK hq,h₃,h₄,mul_le_mul_of_nonneg_right (solo_budget w) hcard,
    mul_le_mul_of_nonneg_left hp' (mul_nonneg hcard hτ.le)]
end
end Transition.Field
#print axioms Transition.Field.solo_concentration
