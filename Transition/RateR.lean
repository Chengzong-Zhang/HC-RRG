import Transition.RateRBounds
import Transition.RateCutSemantic
import Transition.GeometryVacancyRaw
import Transition.GeometryVacancyAll

namespace Transition
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n}

/-- R2 (rate:R). The event works even for fields whose upper bound is one. -/
def RateR (d n : ℕ) (G : Graph n) :=
  ∀ H : Finset (Fin n), (H.card:ℝ) ≤ 5*N n d*L d^11 →
  ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (∀ i ∉ H, w i = 0) →
    let a := d*rateAvg w
    let R := rateAvg (Vacancy.raw G H w)
    a ≤ 3*L d →
      R ≤ 2*exp (-a)+L d^15/d ∧ (a ≤ L d-17*Real.log (L d) → (1/2)*exp (-a) ≤ R)

theorem rate_R_of_grid (r : RReady d) (hn : 0 < n)
    (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hc : CriticalCut 1000 (1/2) d G) (hg : rGrid d n G) : RateR d n G := by
  intro H hs w hw hsw
  have hm : d*rateAvg w = Vacancy.mass d w := by unfold rateAvg Vacancy.mass; ring
  have he : rateAvg (Vacancy.raw G H w) = (∑ i : Outside H, vertexVacancy G w i.val)/n := by
    unfold rateAvg Vacancy.raw
    rw [outside_sum]
    <;> rfl
  dsimp only
  rw [hm,he]
  exact r_estimate r hn hG hc hg hs hw hsw

theorem rate_R_whp :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (RateR d) := by
  filter_upwards [r_ready] with d r
  intro ε hε
  obtain ⟨m,hm⟩ := joint_event (r_grid_whp r)
    (critical_cut_whp r.log r.pos (by norm_num : (0:ℝ)<1/2) (by norm_num)) ε hε
  refine ⟨m,fun n hn he hd => (hm n hn he hd).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card (fun G hG => ?_)
  simp only [mem_filter] at hG ⊢
  exact ⟨mem_univ _,rate_R_of_grid r (r.pos.trans hd) G.property hG.2.2 hG.2.1⟩

theorem rate_tests_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d
    (fun n G => (RateCut d n G ∧ RateThin d n G) ∧ RateR d n G) := by
  filter_upwards [rate_cut_thin_whp,rate_R_whp] with d h h'
  exact joint_event h h'

def RateTestsSemantic (d n : ℕ) (G : SimpleGraph (Fin n)) :=
  RateCutThinSemantic d n G ∧
  ∀ B : ℝ, 1 < B → ∀ H : Finset (Fin n), (H.card:ℝ) ≤ 5*((n:ℝ)/d)*(Real.log d)^11 →
  ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ B/(1+B)) → (∀ i ∉ H, w i = 0) →
    let a := d*((∑ i, w i)/n)
    let R := (∑ i : Fin n, if i ∉ H then ∏ j ∈ univ.filter (G.Adj i), (1-w j) else 0)/n
    a ≤ 3*Real.log d →
      R ≤ 2*exp (-a)+(Real.log d)^15/d ∧
      (a ≤ Real.log d-17*Real.log (Real.log d) → (1/2)*exp (-a) ≤ R)

theorem rate_tests_semantic (h : (RateCut d n G ∧ RateThin d n G) ∧ RateR d n G) :
    RateTestsSemantic d n G := by
  refine ⟨rate_cut_thin_semantic G h.1.1 h.1.2,?_⟩
  intro B hB H hs w hw hsw
  have hB' : B/(1+B) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact h.2 H hs w (fun i => ⟨(hw i).1,(hw i).2.trans hB'⟩) hsw

theorem rate_tests_semantic_proved :
    ∃ D : ℕ, ∀ d ≥ D, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
    let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧
    1-ε ≤ ((univ.filter (fun G : Ω => RateTestsSemantic d n G.val)).card:ℝ)/Fintype.card Ω := by
  apply eventually_atTop.mp
  filter_upwards [rate_tests_whp] with d h ε hε
  have hh : WithHighProbabilityDegree d (RateTestsSemantic d) :=
    whp_pair h h (fun _ _ _ hk _ => rate_tests_semantic hk)
  obtain ⟨n₀,h₀⟩ := hh (min ε (1/2)) (by positivity)
  refine ⟨n₀,fun n hn he hd' => ?_⟩
  have hp := h₀ n hn he hd'
  unfold uniformProb at hp
  constructor
  · change 0 < Fintype.card (RegularGraph d n)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
    linarith [min_le_right ε (1/2)]
  · exact (sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp

end
end Transition
#print axioms Transition.rate_R_whp
#print axioms Transition.rate_tests_whp
#print axioms Transition.rate_tests_semantic_proved
