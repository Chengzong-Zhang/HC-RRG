import Transition.GeometryVacancyRaw
import Transition.GeometryVacancyClaim

namespace Transition
noncomputable section
open P8Hardcore Real Finset Classical Filter

/-- R2 1460–1488, written with all-vertex sums and counts of actual exterior
neighbors. Products, clipping, and the three normalizations are explicit. -/
def VacancySemantic (C : ℝ) (d n : ℕ) (G : SimpleGraph (Fin n)) :=
  let β := (0.000001/(C+1))/10000
  let D := (d:ℝ)^(-β)
  let v := (d:ℝ)^(-(β/100))
  let A := (n:ℝ)/d
  let l := Real.log d
  ∀ H : Finset (Fin n), ∀ w : Fin n → ℝ,
    (∀ i, 0 ≤ w i ∧ w i ≤ 0.514) → (∀ i ∉ H, w i = 0) →
    let B := (d:ℝ)*((∑ i, w i)/n)
    let R (j : Fin n) := if j ∉ H then (∏ i ∈ univ.filter (G.Adj j), (1-w i)) else 0
    let z (j : Fin n) := min (R j) (D^2)
    let test (Y : Finset (Fin n)) (a : ℝ) :=
      Y ⊆ H ∧ Y.card = ⌊v*A⌋₊ ∧ ∀ i ∈ Y, a*d ≤
        ((univ.filter (fun j => G.Adj i j ∧ j ∉ H)).card:ℝ)
    let hit (Y : Finset (Fin n)) (f : Fin n → ℝ) :=
      (∑ j, if 0 < (Y.filter (G.Adj j)).card then f j else 0)/(n:ℝ)
    let e := ((univ.filter (fun j => D^2 < R j)).card:ℝ)
    ((H.card:ℝ) ≤ 5*A*l*(d:ℝ)^β → B ≤ 0.986*l →
      (d:ℝ)^(-0.99:ℝ) ≤ (∑ j, R j)/n ∧
      ∀ Y, test Y 0.9 → 0.25*v*((∑ j, R j)/n) ≤ hit Y R) ∧
    ((H.card:ℝ) ≤ 10*A*l → 0.984*l ≤ B → B ≤ (1+β/4)*l →
      |((d:ℝ)*((∑ j, z j)/n))/(d*exp (-B))-1| ≤ 7*(d:ℝ)^(-β/3) ∧
      0 < (∑ j, z j)/n ∧ e ≤ l^2*A ∧
      ∀ Y, test Y (1-v) →
        v*(1-(∑ i ∈ Y, w i)/Y.card-23*v) ≤ hit Y z/((∑ j, z j)/n)) ∧
    ((H.card:ℝ) ≤ 10*A*l → (1+β/6)*l ≤ B →
      (d:ℝ)*((∑ j, z j)/n) ≤ 2*(d:ℝ)^(-β/6) ∧ e ≤ l^2*A)

def Lemma64Semantic : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ D : ℕ, ∀ d ≥ D,
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
    let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧
    1-ε ≤ ((univ.filter (fun G : Ω => VacancySemantic C d n G.val)).card:ℝ)/Fintype.card Ω

namespace Vacancy
variable {n d : ℕ} {G : Graph n} {C : ℝ}

theorem semantic_bridge (hd : 0 < d) (hn : 0 < n)
    (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hc : Claim d (jointSmall C/10000) n G) : VacancySemantic C d n G := by
  let β := jointSmall C/10000
  have hp : 0 < (n:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have he : ((d:ℝ)^(-β))^2 = trunc d β := by
    unfold trunc power
    rw [sq,← rpow_add hd']
    congr 1
    ring
  have hM : 0 ≤ trunc d β := by unfold trunc power; positivity
  intro H w hw hsw B R z test hit e
  have test_eq (Y : Finset (Fin n)) (a : ℝ) (ht : test Y a) :
      Y ⊆ H ∧ Y.card = ⌊y d β*N n d⌋₊ ∧ ∀ i ∈ Y, a*d ≤ (d:ℝ)-degreeInto G H i :=
    ⟨ht.1,ht.2.1,fun i hi => (ht.2.2 i hi).trans_eq (outside_degree hG H i)⟩
  have hB : B = mass d w := by unfold B mass; ring
  have hD : ((d:ℝ)^(-((0.000001/(C+1))/10000):ℝ))^2 = trunc d β := he
  have hR : ∑ i, R i = total G H w 1 := raw_total G H w hw
  have hr : ∑ i, z i = total G H w (trunc d β) := by
    unfold z
    rw [hD]
    exact raw_trimmed _ _ _ hM
  have ht (Y : Finset (Fin n)) : hit Y z = tested G H Y w (trunc d β)/n := by
    unfold hit z
    rw [hD]
    exact congrArg (· / (n:ℝ)) (raw_trimmed_tested G H Y w hM)
  have hE : e = graphExcess G H w (trunc d β) := by
    unfold e
    simp only [hD]
    exact raw_excess _ _ _ hM
  have hz : (d:ℝ)*((∑ i, z i)/n) = d/(n:ℝ)*total G H w (trunc d β) := by rw [hr]; ring
  obtain ⟨h₁,h₂,h₃⟩ := hc H w hw hsw
  rw [hB,hz,hR,hr,hE]
  refine ⟨?_,?_,fun hs h => h₃ hs h⟩
  · intro hs hb
    refine ⟨(h₁ hs hb).1,?_⟩
    intro Y hY
    have hh : hit Y R = tested G H Y w 1/n := congrArg (· / (n:ℝ)) (raw_tested G H Y w hw)
    rw [hh,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((h₁ hs hb).2 Y (test_eq Y _ hY)) hp.le
  · intro hs hlo hhi
    obtain ⟨ha,hb,hc',hh⟩ := h₂ hs hlo hhi
    refine ⟨ha,div_pos hb hp,hc',?_⟩
    intro Y hY
    rw [ht,div_div_div_cancel_right₀ hp.ne']
    exact hh Y (test_eq Y _ hY)

end Vacancy
end
end Transition
#print axioms Transition.Vacancy.semantic_bridge

