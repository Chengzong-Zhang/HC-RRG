import Transition.Literal
import Transition.Implications
import Transition.Sample

namespace Transition

open Classical Finset Filter P8Hardcore
noncomputable section
set_option maxHeartbeats 850000

namespace Native11

variable {m : ℕ} (G : Graph m) (z : ℝ)

def stepProbability (X Y : State G) : ℝ :=
  (∑ i, literalSite G z i X Y) / m

def after (X : State G) : ℕ → State G → ℝ
  | 0, Y => if X = Y then 1 else 0
  | t + 1, Y => ∑ Z, after X t Z * stepProbability G z Z Y

def tv (X : State G) (t : ℕ) : ℝ :=
  (∑ Y, |after G z X t Y - literalMass G z Y|) / 2

def mixingTimeAt (ε : ℝ) (t : ℕ) :=
  (∀ X, tv G z X t ≤ ε) ∧ ∀ u < t, ∃ X, ε < tv G z X u

theorem stepProbability_eq (hz : 0 < z) (X Y : State G) :
    stepProbability G z X Y = heatBath G z X Y := by
  simpa only [stepProbability, Fintype.card_fin] using literal_kernel G z hz X Y

theorem after_eq (hz : 0 < z) (X : State G) (t : ℕ) :
    after G z X t = (evolve (heatBath G z))^[t] (pointMass X) := by
  induction t with
  | zero =>
    funext Y
    simp [after, pointMass, eq_comm]
  | succ t ih =>
    funext Y
    rw [Function.iterate_succ_apply', after, evolve]
    simp only [ih, stepProbability_eq G z hz]

theorem tv_eq (hz : 0 < z) (X : State G) (t : ℕ) :
    tv G z X t = distAt G z t X := by
  unfold tv distAt totalVariation
  rw [after_eq G z hz, literal_law]

theorem mixingTimeAt_eq (hz : 0 < z) (ε : ℝ) (t : ℕ) :
    mixingTimeAt G z ε t ↔ First G z ε t := by
  unfold mixingTimeAt First Hit
  simp only [tv_eq G z hz, distAt, not_forall, not_le]

def graphEvent (d : ℕ) (P : ∀ n, Graph n → Prop) :=
  ∀ η : ℝ, 0 < η → ∃ M, ∀ n ≥ M, Even (n * d) → d < n →
    0 < Fintype.card (RegularGraph d n) ∧
    1 - η ≤ ((univ.filter fun G : RegularGraph d n => P n G.val).card : ℝ) /
      Fintype.card (RegularGraph d n)

theorem graphEvent_of {d : ℕ} {P : ∀ n, Graph n → Prop}
    (h : WithHighProbabilityDegree d P) : graphEvent d P := by
  intro η hη
  obtain ⟨M, hM⟩ := h η hη
  refine ⟨M, fun n hn hp hd => ⟨?_, hM n hn hp hd⟩⟩
  letI : Nonempty (RegularGraph d n) := regular_sample hd hp
  exact Fintype.card_pos

theorem graphEvent_mono {d : ℕ} {P Q : ∀ n, Graph n → Prop}
    (h : WithHighProbabilityDegree d P) (hq : ∀ n G, P n G → Q n G) :
    graphEvent d Q := by
  apply graphEvent_of
  intro η hη
  obtain ⟨M, hM⟩ := h η hη
  exact ⟨M, fun n hn he hd => (hM n hn he hd).trans (prob_mono fun G hG => hq n G hG)⟩

end Native11

def Theorem11Semantic : Prop :=
  (∀ᶠ d : ℕ in atTop, ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ Native11.graphEvent d (fun n G =>
    ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∃ t, Native11.mixingTimeAt G z ε t ∧
        a * n * Real.log (n / ε) ≤ t ∧ (t : ℝ) ≤ A * n * Real.log (n / ε))) ∧
  (∀ z : ℝ, 1 < z → ∀ r : ℝ, 0 < r → r < Real.log ((1 + z)^2 / (4*z)) →
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, Real.log ((1 + z)^2 / (4*z)) < R →
      ∀ᶠ d : ℕ in atTop, Native11.graphEvent d (fun n G =>
        let rate := (n : ℝ) / d * Real.log d
        (∀ X : State G, (∀ Y : State G, Y.val.card ≤ X.val.card) →
          1 - Real.exp (-c * rate) ≤ Native11.tv G z X ⌈Real.exp (r * rate)⌉₊) ∧
        ∃ t, Native11.mixingTimeAt G z (1/4) t ∧
          Real.exp (r * rate) ≤ t ∧ (t : ℝ) ≤ Real.exp (R * rate)))

theorem theorem11_semantic_of (h : Theorem11) : Theorem11Semantic := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1] with d hd
    obtain ⟨a, A, ha, hA, h⟩ := hd
    refine ⟨a, A, ha, hA, ?_⟩
    exact Native11.graphEvent_mono h fun n G hg z hz hz' ε hε hε' => by
      obtain ⟨t, ht, hlow, hhigh⟩ := hg z hz hz' ε hε hε'
      exact ⟨t, (Native11.mixingTimeAt_eq G z hz ε t).mpr ht, hlow, hhigh⟩
  intro z hz r hr hI
  obtain ⟨c, hc, hh⟩ := h.2 z hz r hr hI
  refine ⟨c, hc, fun R hR => ?_⟩
  have hz' : 0 < z := zero_lt_one.trans hz
  filter_upwards [hh R hR] with d hd
  exact Native11.graphEvent_mono hd fun n G hg => by
    obtain ⟨hstart, t, ht, hlow, hhigh⟩ := hg
    have hr' : r * ((n : ℝ) / d * Real.log d) = r * N n d * L d := by unfold N L; ring
    have hR' : R * ((n : ℝ) / d * Real.log d) = R * N n d * L d := by unfold N L; ring
    have hc' : -c * ((n : ℝ) / d * Real.log d) = -c * N n d * L d := by unfold N L; ring
    simp only [hr', hR', hc', Native11.tv_eq G z hz']
    exact ⟨hstart, t, (Native11.mixingTimeAt_eq G z hz' _ _).mpr ht, hlow, hhigh⟩

/-- The positive-activity consequence for the original P8 question along
even graph sizes, expressed using the conditional single-site sampler. -/
def P8PositiveSemantic : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ n ≥ M, Even n → d < n →
      0 < Fintype.card (RegularGraph d n) ∧
      1 - η ≤ ((univ.filter fun G : RegularGraph d n =>
        ∀ z : ℝ, 0 < z → z ≤ (d : ℝ)^(-δ) → ∃ t : ℕ, (t : ℝ) ≤ C*(n : ℝ)^2 ∧
          ∀ X, Native11.tv G.val z X t ≤ 1/4).card : ℝ) / Fintype.card (RegularGraph d n)

private theorem p8_event_mono (d n : ℕ) (δ C : ℝ) :
    uniformProb d n (fun G => ∀ z : ℝ, 0 < z → z ≤ power d (-δ) →
      ∃ t : ℕ, (t : ℝ) ≤ C * (n : ℝ)^2 ∧
        Hit (law G z) (heatBath G z) (1/4) t) ≤
    uniformProb d n (fun G => ∀ z : ℝ, 0 < z → z ≤ (d : ℝ)^(-δ) →
      ∃ t : ℕ, (t : ℝ) ≤ C * (n : ℝ)^2 ∧
        ∀ X, Native11.tv G z X t ≤ 1/4) := by
  apply prob_mono
  intro G hG z hz hzu
  obtain ⟨t, ht, hhit⟩ := hG z hz hzu
  exact ⟨t, ht, fun X => (Native11.tv_eq G z hz X t).trans_le (hhit X)⟩

theorem p8Positive_semantic_of (h : P8Positive) : P8PositiveSemantic := by
  intro δ hδ
  obtain ⟨D, hD, hd⟩ := h δ hδ
  refine ⟨D,hD,fun d hd' => ?_⟩
  obtain ⟨C,hC,hg⟩ := hd d hd'
  refine ⟨C,hC,fun η hη => ?_⟩
  obtain ⟨M,hM⟩ := hg η hη
  refine ⟨M,fun n hn he hdn => ?_⟩
  letI : Nonempty (RegularGraph d n) := regular_sample hdn (he.mul_right d)
  exact ⟨Fintype.card_pos, (hM n hn he hdn).trans (p8_event_mono d n δ C)⟩

end
end Transition

#print axioms Transition.theorem11_semantic_of
#print axioms Transition.p8Positive_semantic_of
