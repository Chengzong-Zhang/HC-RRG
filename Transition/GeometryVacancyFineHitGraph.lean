import Transition.GeometryVacancyFineHitBlock
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy EscapeMarks
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

open P8Hardcore

def marks (G : Graph n) (f : Fin n → C) (J : C → Prop) (i : Fin n) :=
  ∑ j ∈ univ.filter (G.Adj i), markFlag J (f j)

omit [Fintype C] in
theorem graph_marks {p : P8Hardcore.Pairing (Stub n d)} (hp : Realizes G p)
    (H : Finset (Fin n)) (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (J : C → Prop) (j : Outside H) :
    markSum (markFlag J)
      (fun i => outside (splitSlots H d) (vertexColor H d f) blank p (j,i)) =
      marks G f J j.val := by
  unfold markSum marks
  apply sum_bij (fun i _ => (p.val (j.val,i)).1)
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,(hp.2 _ _).mpr ⟨i,rfl⟩⟩
  · exact fun _ _ _ _ h => hp.1 j.val h
  · intro i hi
    obtain ⟨k,hk⟩ := (hp.2 _ _).mp (mem_filter.mp hi).2
    exact ⟨k,mem_univ _,hk⟩
  · intro i _
    dsimp only [outside]
    rw [partner_color H f blank hf]
    rfl

def Control (d : ℕ) (H : Finset (Fin n)) (f : Fin n → C) (blank : C)
    (w : C → ℝ) (J : C → Prop) (U : ℝ → ℝ → ℝ) (v δ : ℝ) (G : Graph n) :=
  ∃ p : C → ℝ, (∀ c, 0 ≤ p c) ∧ (∑ c, p c = 1) ∧
    (∀ r : C → ℝ, r blank = 0 → Vacancy.expectation p r = graphSlot G d H f r) ∧
    (Vacancy.expectation (colorWeight (A:=Fin d) p) (fun x => block w J U x ^ 2) ≤ v →
      |(∑ i : Outside H, U (vertexVacancy G (w ∘ f) i.val) (marks G f J i.val)) -
        Fintype.card (Outside H)*Vacancy.expectation (colorWeight (A:=Fin d) p) (block w J U)| ≤
      Fintype.card (Outside H)*δ)

theorem graph_control [NeZero d] (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (J : C → Prop) (U : ℝ → ℝ → ℝ)
    (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.5002) (hu : Bounded U M A)
    (hM : 0 < M) (hv : 0 ≤ v) (hδ : 0 < δ) :
    simpleAndFailureProbability d n (Control d H f blank w J U v δ) ≤
      ((Fintype.card (Outside H × Fin d):ℝ)+1)^Fintype.card C *
        (2*exp (-(Fintype.card (Outside H):ℝ)*δ^2/(4*(v+M*δ)))) := by
  let e := splitSlots H d
  let a := vertexColor H d f
  let b := block (d:=d) w J U
  let good := fun p => Vacancy.expectation (colorWeight (slotLaw e a blank p))
    (fun x => b x ^ 2) ≤ v
  let test := fun p => good p ∧ blockDeviation (slotLaw e a blank p) b δ (outside e a blank p)
  have hi (p σ) : good (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) ↔ good p := by
    unfold good slotLaw
    rw [outside_relabel,empirical_perm]
  have hU (x : Fin d → C) : |b x| ≤ M := by
    obtain ⟨h₁,h₂,h₃⟩ := unit w J hw x
    obtain ⟨h₀,h₄,_⟩ := hu _ _ h₁ h₂ h₃
    exact abs_le.mpr ⟨(neg_nonpos.mpr hM.le).trans h₀,h₄⟩
  refine (graph_risk test _ ?_).trans ?_
  · intro G p hp hf'
    let q := slotLaw e a blank p
    have h₀ (c) : 0 ≤ q c := by unfold q slotLaw empirical; positivity
    have h₁ (r : C → ℝ) (hr : r blank = 0) : Vacancy.expectation q r = graphSlot G d H f r :=
      graph_slot_eq hp H f blank r hr
    have h₂ : good p := by
      by_contra h
      exact hf' ⟨q,h₀,empirical_sum _,h₁,fun h' => False.elim (h h')⟩
    refine ⟨h₂,?_⟩
    by_contra h
    apply hf'
    refine ⟨q,h₀,empirical_sum _,h₁,fun _ => ?_⟩
    unfold blockDeviation at h
    simp only [e,a,b,block,graph_vacancy hp H f blank hf,graph_marks hp H f blank hf] at h
    exact le_of_not_ge h
  refine (le_of_eq ?_).trans (outside_deviation e a blank b good hi hM hv hδ hU (fun _ h => h))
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
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.graph_control



