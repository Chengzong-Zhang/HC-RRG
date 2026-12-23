import Transition.GeometryVacancyBias

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {C : Type} [Fintype C]

def pairingRisk {A : Type} [Fintype A] (test : P8Hardcore.Pairing A → Prop) :=
  (∑ p, if test p then (1:ℝ) else 0) / Fintype.card (P8Hardcore.Pairing A)

theorem risk_injection {A B : Type} {I : Fintype A} {J K : Fintype B}
    (P : A → Prop) {dp : DecidablePred P} (Q : B → Prop) {dq : DecidablePred Q}
    (e : A → B) (he : Function.Injective e) (h : ∀ a, P a → Q (e a)) :
    ((@filter A P dp (@univ A I)).card:ℝ)/@Fintype.card B J ≤
      (∑ b ∈ @univ B K, @ite ℝ (Q b) (dq b) 1 0) / @Fintype.card B K := by
  letI := dp
  letI := dq
  obtain rfl : J = K := Subsingleton.elim _ _
  rw [sum_boole]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  apply card_le_card_of_injOn e
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, h _ (mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ eq => he eq

theorem graph_risk (test : P8Hardcore.Pairing (Stub n d) → Prop)
    (E : Graph n → Prop) (h : ∀ G p, Realizes G p → ¬ E G → test p) :
    simpleAndFailureProbability d n E ≤ pairingRisk test := by
  unfold pairingRisk simpleAndFailureProbability simplePairingCount
  apply @risk_injection _ _ _ _ _ _ _ _ _ (fun p : SimplePairing n d => p.val)
  · exact fun _ _ eq => Subtype.ext eq
  · exact fun p => h _ _ p.property.choose_spec
def observedProduct (G : Graph n) (H : Finset (Fin n)) (f : Fin n → C)
    (w : C → ℝ) (Y : C → Prop) (M : ℝ) :=
  ∑ j : Outside H, if ∃ i, G.Adj j.val i ∧ Y (f i)
    then min (vertexVacancy G (w ∘ f) j.val) M else 0

theorem observed_eq {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)} (hp : Realizes G p)
    (H : Finset (Fin n)) (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (Y : C → Prop) (M : ℝ) :
    observedProduct G H f w Y M =
      ∑ i : Outside H, scored w Y M
        (fun j => outside (splitSlots H d) (vertexColor H d f) blank p (i,j)) := by
  unfold observedProduct
  apply sum_congr rfl
  intro j _
  unfold scored
  simp only [graph_vacancy hp H f blank hf,graph_hits hp H f blank hf Y j]

def reference (G : Graph n) (d : ℕ) (H : Finset (Fin n))
    (f : Fin n → C) (blank : C) (w : C → ℝ) (Y : C → Prop) :=
  hitMean d (graphMoment G d H f blank (fun c => 1-w c))
    (graphMoment G d H f blank (fun c => if Y c then 1-w c else 0))

def productControl (d : ℕ) (H : Finset (Fin n)) (f : Fin n → C)
    (blank : C) (w : C → ℝ) (Y : C → Prop) (M δ v : ℝ) (G : Graph n) :=
  exp (-(1.486*d*graphMoment G d H f blank w)) ≤ v →
  |observedProduct G H f w Y M - Fintype.card (Outside H)*reference G d H f blank w Y| ≤
    Fintype.card (Outside H)*(δ+v/M)

theorem product_witness [NeZero d] {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)}
    (hp : Realizes G p) (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (Y : C → Prop) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514)
    {M δ v : ℝ} (hM : 0 < M) (hb : ¬productControl d H f blank w Y M δ v G) :
    let e := splitSlots H d
    let a := vertexColor H d f
    exp (-(1.486*d*expectation (slotLaw e a blank p) w)) ≤ v ∧
      blockDeviation (slotLaw e a blank p) (scored w Y M) δ (outside e a blank p) := by
  intro e a
  unfold productControl at hb
  push_neg at hb
  obtain ⟨hv,hbad⟩ := hb
  have hm (r : C → ℝ) : graphMoment G d H f blank r =
      expectation (slotLaw e a blank p) r := (graph_moment_eq hp H f blank _).symm
  rw [hm] at hv
  refine ⟨hv,?_⟩
  let u := slotLaw e a blank p
  have hs := scored_bias (d:=d) u w Y (fun _ => by unfold u slotLaw empirical; positivity)
    (empirical_sum _) hM hw
  dsimp only at hs
  have hs' := hs.2.trans (div_le_div_of_nonneg_right hv hM.le)
  rw [reference,hm,hm,observed_eq hp H f blank hf] at hbad
  change Fintype.card (Outside H)*(δ+v/M) <
    |(∑ i : Outside H, scored w Y M (fun j => outside e a blank p (i,j))) -
      Fintype.card (Outside H)*hitMean d (expectation u (fun c => 1-w c))
        (expectation u (fun c => if Y c then 1-w c else 0))| at hbad
  unfold blockDeviation
  by_contra! hh
  have h₁ := mul_le_mul_of_nonneg_left hs.1 (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Outside H)))
  have h₂ := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Outside H)))
  have h₃ := abs_lt.mp hh
  have h₄ := lt_abs.mp hbad
  unfold u at h₁ h₂ h₄
  have h₅ := le_trans h₁ h₂
  rcases h₄ with h|h <;> linarith only [h₁,h₂,h₃.1,h₃.2,h,h₅]


theorem graph_product_control [NeZero d]
    (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (Y : C → Prop) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514)
    {M δ v : ℝ} (hM : 0 < M) (hv₀ : 0 ≤ v) (hδ : 0 < δ) :
    simpleAndFailureProbability d n (productControl d H f blank w Y M δ v) ≤
      ((Fintype.card (Outside H × Fin d):ℝ)+1)^Fintype.card C *
        (2*exp (-(Fintype.card (Outside H):ℝ)*δ^2/(4*(v+M*δ)))) := by
  let e := splitSlots H d
  let a := vertexColor H d f
  let test := fun p => exp (-(1.486*d*expectation (slotLaw e a blank p) w)) ≤ v ∧
      blockDeviation (slotLaw e a blank p) (scored w Y M) δ (outside e a blank p)
  refine (graph_risk test _ (fun _ _ hp => product_witness hp H f blank hf w Y hw hM)).trans ?_
  refine (le_of_eq ?_).trans (outside_products e a blank w Y hw hM hv₀ hδ)
  unfold pairingRisk
  apply congrArg₂ (· / ·)
  · apply sum_congr (congrArg (fun I : Fintype (P8Hardcore.Pairing (Stub n d)) =>
      @univ _ I) (Subsingleton.elim _ _))
    intro p _
    unfold test
    split_ifs <;> rfl
  · exact congrArg (fun I : Fintype (P8Hardcore.Pairing (Stub n d)) =>
      (@Fintype.card _ I:ℝ)) (Subsingleton.elim _ _)

end
end Transition.Vacancy
#print axioms Transition.Vacancy.graph_product_control




