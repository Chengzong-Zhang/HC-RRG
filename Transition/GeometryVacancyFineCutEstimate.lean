import Transition.GeometryVacancyFineCutBilinear
namespace Transition.Field.Fine.Cut
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {A B C M m τ η : ℝ} {x y w : Fin n → ℝ}


theorem factor (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d) (x : Fin n → ℝ) (hM : 0 ≤ M) :
    D d n*coefficient d x+E d*M ≤
      5005*L d*(√(quad x/N n d) + M + power d (-1.5)) := by
  have hp : 0 < N n d := by unfold N; positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hl := zero_le_one.trans hL
  have hq : 0 ≤ quad x := sum_nonneg fun _ _ => sq_nonneg _
  have he : √((N n d)⁻¹)*√(n:ℝ) = √(d:ℝ) := by
    rw [← sqrt_mul (by positivity),show (N n d)⁻¹*n=(d:ℝ) by unfold N; field_simp]
  have he' : √(d:ℝ)*(1/(d:ℝ)^2) = power d (-1.5) := by
    rw [one_div,← div_eq_mul_inv,sqrt_eq_rpow,power,
      show (-1.5:ℝ) = 1/2-(↑(2:ℕ):ℝ) by norm_num,rpow_sub hd',rpow_natCast]
  have hq' : √((N n d)⁻¹)*√(quad x) = √(quad x/N n d) := by
    rw [← sqrt_mul (by positivity),inv_mul_eq_div]
  have h : D d n*coefficient d x = 5005*L d*(√(quad x/N n d)+power d (-1.5)) := by
    unfold D coefficient offset
    rw [show 1001*√(L d)*√((N n d)⁻¹)*(5*√(L d)*(√(quad x)+√(n:ℝ)*(1/(d:ℝ)^2))) =
      5005*(√(L d))^2*(√((N n d)⁻¹)*√(quad x)+√((N n d)⁻¹)*√(n:ℝ)*(1/(d:ℝ)^2)) by ring,
      sq_sqrt hl,hq',he,he']
  rw [h,E]
  linarith only [mul_nonneg hl hM]

def Estimate (d n : ℕ) (G : Graph n) :=
  ∀ (x y : Fin n → ℝ) (M m : ℝ), 0 ≤ M → M ≤ 1 → 0 ≤ m → m ≤ 1 →
    (∀ i, 0 ≤ x i ∧ x i ≤ M) → (∀ i, 0 ≤ y i ∧ y i ≤ m) →
    |bilinear G x y/N n d-(vol x/N n d)*(vol y/N n d)| ≤
      5005*L d*((vol x/N n d)*(√(quad y/N n d)+m+power d (-1.5))+
        (vol y/N n d)*(√(quad x/N n d)+M+power d (-1.5)))

theorem estimate (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d)
    (hg : Grid d d n G) : Estimate d n G := by
  intro x y M m hM hM' hm hm' hx hy
  have hp : 0 < N n d := by unfold N; positivity
  have hv : 0 ≤ vol x := sum_nonneg fun i _ => (hx i).1
  have hw : 0 ≤ vol y := sum_nonneg fun i _ => (hy i).1
  have h := (weighted hd hn hL hg hM hM' hx hm hm' hy).trans
    (add_le_add (mul_le_mul_of_nonneg_left (factor hd hn hL y hm) hv)
      (mul_le_mul_of_nonneg_left (factor hd hn hL x hM) hw))
  rw [show bilinear G x y/N n d-(vol x/N n d)*(vol y/N n d) =
      (bilinear G x y-vol x*vol y/N n d)/N n d by ring,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right h hp.le).trans_eq (by ring)

theorem estimate_whp (hd : 0 < d) (hL : 1 ≤ L d) :
    WithHighProbabilityDegree d (Estimate d) := by
  exact whp_pair (grid_whp hd hL d) (grid_whp hd hL d)
    (fun _ hn _ h _ => estimate hd (hd.trans hn) hL h)

end
end Transition.Field.Fine.Cut
#print axioms Transition.Field.Fine.Cut.estimate_whp

