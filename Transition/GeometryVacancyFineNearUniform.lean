import Transition.GeometryVacancyFineNearExterior
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {x y : Fin n → ℝ}

def admissible (d : ℕ) (x : Fin n → ℝ) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ power d (-0.245)) ∧ avg d x ≤ 10*L d^2 ∧
    avg d (fun i => (x i)^2) ≤ power d (-0.489)

theorem amplitude (q : Degree d) (hy : admissible d y) :
    √(Cut.quad y/N n d)+power d (-0.245)+power d (-1.5) ≤ 3*power d (-0.2445) := by
  have h₁ : √(Cut.quad y/N n d) ≤ power d (-0.2445) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨rpow_nonneg q.hp.le _,?_⟩
    rw [pow_two,q.prod,show (-0.2445:ℝ)+ -0.2445 = -0.489 by norm_num]
    exact hy.2.2
  linarith only [h₁,q.mono (by norm_num : (0.2445:ℝ) ≤ 0.245),
    q.mono (by norm_num : (0.2445:ℝ) ≤ 1.5)]

theorem uniform_cut (q : Degree d) (hG : Cut.Estimate d n G)
    (hx : admissible d x) (hy : admissible d y) :
    |avg d (fun i => x i*(row G y i - avg d y))| ≤ power d (-0.244) := by
  have hd : 0 ≤ power d (-0.245) := rpow_nonneg q.hp.le _
  have hD : power d (-0.245) ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
  have h := hG x y _ _ hd hD hd hD hx.1 hy.1
  have he : avg d (fun i => x i*(row G y i-avg d y)) =
      Cut.bilinear G x y/N n d-(Cut.vol x/N n d)*(Cut.vol y/N n d) := by
    simp only [avg,row,neighbors,sum_filter,Cut.bilinear,Cut.vol,adjacencyEntry,
      ite_mul,one_mul,zero_mul,mul_sub,sum_sub_distrib,← sum_mul]
    ring
  rw [he]
  have hz : 0 ≤ 3 * power d (-0.2445) := mul_nonneg (by norm_num) (rpow_nonneg q.hp.le _)
  have hh (u v : Fin n → ℝ) (hu : admissible d u) (hv : admissible d v) :
      Cut.vol u/N n d*(√(Cut.quad v/N n d)+power d (-0.245)+power d (-1.5))
        ≤ 10*L d^2*(3*power d (-0.2445)) :=
    (mul_le_mul_of_nonneg_left (amplitude q hv)
      (div_nonneg (sum_nonneg fun i _ => (hu.1 i).1) (by unfold N; positivity))).trans
        (mul_le_mul_of_nonneg_right hu.2.1 hz)
  have hL := zero_le_one.trans q.hl
  refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add (hh x y hx hy) (hh y x hy hx))
    (by positivity))).trans ?_
  convert q.absorb (by decide : 3 ≤ 22) (by norm_num : (300300:ℝ) ≤ 1000000000)
    (by norm_num : (0.0001:ℝ) ≤ 0.2445-0.244) using 1
  ring
end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.uniform_cut
