import Transition.GeometryVacancyFieldSection
import Transition.RelaxedNative51

namespace Transition
open Classical Filter Finset MeasureTheory P8Hardcore Band Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000

namespace Native6

/-- q is the probability that a child is occupied given a vacant parent.
No probability of a conditioning cylinder is divided out. -/
def homogeneous {V : Type} (T : SimpleGraph V) (d : ℕ) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ l*(1-q)^d = q ∧
    ∀ v : V, ν.real {s | s v = true} = q/(1+q) ∧
    ∀ u : V, ∀ h : T.Adj v u, ∀ S : Finset V, ∀ hv : v ∈ S,
      (∀ z ∈ S, ∀ p : T.Walk u z, ¬(SimpleGraph.Walk.cons h p).IsPath) →
      ∀ y : ↑S → Bool,
        let C := {s : V → Bool | ∀ j : ↑S, s j.val = y j}
        let a := if y ⟨v,hv⟩ then 0 else q
        ν.real (C ∩ {s | s u = true}) = ν.real C * a ∧
        ν.real (C ∩ {s | s u = false}) = ν.real C * (1-a)

theorem homogeneous_iff {V : Type} {T : SimpleGraph V} {d : ℕ}
    {ν : Measure (V → Bool)} {l : ℝ} :
    homogeneous T d ν l ↔ TreeMarkovLaw T d ν l := by
  constructor
  · rintro ⟨q,hq,hu,hfix,h⟩
    have hw : 0 < 1+q := by positivity
    let p := q/(1+q)
    have hp : 0 < p := div_pos hq hw
    have hp' : p < 1/2 := (div_lt_iff₀ hw).mpr (by linarith)
    have hn : 0 < 1-p := by linarith only [hp']
    have hev : q*(1-p) = p := by unfold p;field_simp
    have he : p/(1-p) = q := (div_eq_iff hn.ne').mpr hev.symm
    refine ⟨p,hp,hp',?_,fun v => ⟨(h v).1,?_⟩⟩
    · rw [he,mul_right_comm,hfix,hev]
    intro u hu S hv hs y c
    obtain ⟨h₁,h₂⟩ := (h v).2 u hu S hv hs y
    rw [he]
    cases c
    · exact h₂
    exact h₁
  rintro ⟨p,hp,hu,hfix,h⟩
  have hn : 0 < 1-p := by linarith only [hu]
  let q := p/(1-p)
  have hq : 0 < q := div_pos hp hn
  have hq' : q < 1 := (div_lt_one hn).mpr (by linarith)
  have he : p = q/(1+q) := by
    rw [eq_div_iff (by positivity : 1+q ≠ 0)]
    unfold q
    field_simp
  refine ⟨q,hq,hq',?_,fun v => ⟨(h v).1.trans he,?_⟩⟩
  · exact (eq_div_iff hn.ne').mpr (by rw [mul_right_comm];exact hfix.symm)
  intro u hu S hv hs y
  exact ⟨(h v).2 u hu S hv hs y true,(h v).2 u hu S hv hs y false⟩

def good (d : ℕ) (E : ∀ n, Graph n → Prop) :=
  0 < d ∧
  (∃! s : ℝ, 0 < s ∧ Real.log (exp 1*d/s) = s/2) ∧
  (∀ s : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 →
    ∃! b₁ : ℝ, Relaxed.Native51.critical d s 1 b₁) ∧
  ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, Even (n*d) → d < n →
    0 < Fintype.card (RegularGraph d n) ∧
    1-ε ≤ ((univ.filter fun J : RegularGraph d n => E n J.val).card:ℝ) /
      Fintype.card (RegularGraph d n)

theorem good_of {d : ℕ} {E : ∀ n, Graph n → Prop} (h : CoarseEvents d E) :
    good d E := by
  refine ⟨h.1,h.2.1.1,fun s hs he => ?_,h.2.2⟩
  simpa only [Relaxed.Native51.critical_one] using h.2.1.2 s ⟨hs,he⟩

def limits (d : ℕ) (E : ∀ n, Graph n → Prop)
    (P : ∀ {V : Type}, SimpleGraph V → V → Measure (V → Bool) → ℝ → Prop) :=
  ∀ (V : Type) [Infinite V] (T : SimpleGraph V) (o : V), T.IsTree →
    (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)), (∀ᶠ i in atTop, E (n i) (G i)) →
    ∀ (s : ∀ i, Fin (n i) → Bool) (c : ∀ i, GraphCover T o (G i) (s i))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
    (∀ F : (V → Bool) → ℝ, Continuous F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      Tendsto (fun i => ∫ w, F (s i ∘ (c i).image w) ∂(c i).law) atTop (𝓝 (∫ x, F x ∂ν))) →
    ∀ l : ℝ, 1/(2*(d:ℝ)) ≤ l → TreeGibbs T ν l → P T o ν l

def rigidity (d : ℕ) (c : ℝ) (E : ∀ n, Graph n → Prop) :=
  limits d E (fun T _ ν l =>
    ∀ s b₁ : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 →
      Relaxed.Native51.critical d s 1 b₁ →
      l ≤ exp (b₁ - (d:ℝ)^(-c)) → homogeneous T d ν l)

def profile (d : ℕ) (c : ℝ) (E : ∀ n, Graph n → Prop) :=
  limits d E (fun T o ν l =>
    l ≤ 1.05 → ¬ homogeneous T d ν l →
    ∀ s : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 →
      let b := Real.log l
      ∃ x : ℝ, 0 < x ∧ x ≤ 0.15 ∧ -0.1 ≤ b-x ∧
        Real.log d - Real.log x + b - x - s*(exp (b-x)/(1+exp (b-x))) ≤ (d:ℝ)^(-2*c) ∧
        |d * ν.real {ω | ω o = true} - (Real.log d+b-Real.log x)| ≤ (d:ℝ)^(-2*c))

theorem rigidity_of {d : ℕ} {c : ℝ} {E : ∀ n, Graph n → Prop}
    (h : Rigid61 d c E) : rigidity d c E := by
  intro V hV T o ht hreg n G he s a ν hν hw l hl hg t b₁ hp hs hb hu
  exact homogeneous_iff.mpr (h V T o ht hreg n G he s a ν hν hw l hl hg t b₁
    ⟨hp,hs⟩ (Relaxed.Native51.critical_one.mp hb) hu)

theorem profile_of {d : ℕ} {c : ℝ} {E : ∀ n, Graph n → Prop}
    (h : Profile62 d c E) : profile d c E := by
  intro V hV T o ht hreg n G he s a ν hν hw l hl hg hu hne t hp hs
  exact h V T o ht hreg n G he s a ν hν hw l hl hg hu
    (fun h' => hne (homogeneous_iff.mpr h')) t ⟨hp,hs⟩

end Native6

def Theorem61Semantic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∃ E, Native6.good d E ∧ Native6.rigidity d c E

def Lemma62Semantic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∃ E, Native6.good d E ∧ Native6.profile d c E

def CoarseSectionSemantic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ E, Native6.good d E ∧ Native6.rigidity d c E ∧ Native6.profile d c E

theorem theorem61_semantic_of (h : Theorem61) : Theorem61Semantic := by
  obtain ⟨c,hc,D,hD⟩ := h
  refine ⟨c,hc,(eventually_ge_atTop D).mono fun d hd => ?_⟩
  obtain ⟨E,hg,hr⟩ := hD d hd
  exact ⟨E,Native6.good_of hg,Native6.rigidity_of hr⟩

theorem lemma62_semantic_of (h : Lemma62) : Lemma62Semantic := by
  obtain ⟨c,hc,D,hD⟩ := h
  refine ⟨c,hc,(eventually_ge_atTop D).mono fun d hd => ?_⟩
  obtain ⟨E,hg,hp⟩ := hD d hd
  exact ⟨E,Native6.good_of hg,Native6.profile_of hp⟩

theorem coarse_section_semantic_of (h : CoarseSection) : CoarseSectionSemantic := by
  obtain ⟨c,hc,D,hD⟩ := h
  refine ⟨c,hc,(eventually_ge_atTop D).mono fun d hd => ?_⟩
  obtain ⟨E,hg,hr,hp⟩ := hD d hd
  exact ⟨E,Native6.good_of hg,Native6.rigidity_of hr,Native6.profile_of hp⟩

theorem theorem61_semantic_proved : Theorem61Semantic := theorem61_semantic_of theorem61_proved
theorem lemma62_semantic_proved : Lemma62Semantic := lemma62_semantic_of lemma62_proved
theorem coarse_section_semantic_proved : CoarseSectionSemantic :=
  coarse_section_semantic_of coarse_section_proved

end
end Transition

#print axioms Transition.Native6.homogeneous_iff
#print axioms Transition.theorem61_semantic_proved
#print axioms Transition.lemma62_semantic_proved
#print axioms Transition.coarse_section_semantic_proved
