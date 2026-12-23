import Transition.GeometryVacancyProducts

namespace Transition.Vacancy
noncomputable section
open Classical Finset P8Hardcore
variable {n d : ℕ} {C : Type}

abbrev Inside (H : Finset (Fin n)) := {i // i ∈ H}
abbrev Outside (H : Finset (Fin n)) := {i // i ∉ H}

def splitSlots (H : Finset (Fin n)) (d : ℕ) :
    ((Inside H × Fin d) ⊕ (Outside H × Fin d)) ≃ Stub n d where
  toFun := Sum.elim (fun x => (x.1.val,x.2)) (fun x => (x.1.val,x.2))
  invFun := fun x => if h : x.1 ∈ H then .inl (⟨x.1,h⟩,x.2) else .inr (⟨x.1,h⟩,x.2)
  left_inv := by
    rintro (⟨⟨i,hi⟩,j⟩|⟨⟨i,hi⟩,j⟩) <;> simp [hi]
  right_inv := by
    rintro ⟨i,j⟩
    by_cases h : i ∈ H <;> simp [h]

def vertexColor (H : Finset (Fin n)) (d : ℕ) (f : Fin n → C) (x : Inside H × Fin d) := f x.1.val

theorem partner_color (H : Finset (Fin n)) (f : Fin n → C) (blank : C)
    (hf : ∀ i ∉ H, f i = blank) (x : Stub n d) :
    stubColor (splitSlots H d) (vertexColor H d f) blank x = f x.1 := by
  rcases x with ⟨i,j⟩
  by_cases hi : i ∈ H
  · simp [stubColor,splitSlots,vertexColor,hi]
  · simp [stubColor,splitSlots,vertexColor,hi,hf i hi]

def vertexVacancy (G : Graph n) (w : Fin n → ℝ) (j : Fin n) :=
  ∏ i ∈ univ.filter (G.Adj j), (1-w i)

theorem graph_vacancy {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)} (hp : Realizes G p)
    (H : Finset (Fin n)) (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (w : C → ℝ) (j : Outside H) :
    vacancy (fun c => 1-w c)
      (fun i => outside (splitSlots H d) (vertexColor H d f) blank p (j,i)) =
      vertexVacancy G (w ∘ f) j.val := by
  unfold vacancy vertexVacancy
  apply prod_bij (fun i _ => (p.val (j.val,i)).1)
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,(hp.2 _ _).mpr ⟨i,rfl⟩⟩
  · exact fun _ _ _ _ h => hp.1 j.val h
  · intro i hi
    obtain ⟨k,hk⟩ := (hp.2 _ _).mp (mem_filter.mp hi).2
    exact ⟨k,mem_univ _,hk⟩
  · intro i _
    dsimp only [outside]
    rw [partner_color H f blank hf]
    rfl

theorem graph_hits {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)} (hp : Realizes G p)
    (H : Finset (Fin n)) (f : Fin n → C) (blank : C) (hf : ∀ i ∉ H, f i = blank)
    (Y : C → Prop) (j : Outside H) :
    hits Y (fun i => outside (splitSlots H d) (vertexColor H d f) blank p (j,i)) ↔
      ∃ i, G.Adj j.val i ∧ Y (f i) := by
  unfold hits
  simp only [outside,partner_color H f blank hf]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨(p.val (j.val,i)).1,(hp.2 _ _).mpr ⟨i,rfl⟩,h⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨k,rfl⟩ := (hp.2 _ _).mp hi
    exact ⟨k,h⟩

end
end Transition.Vacancy
#print axioms Transition.Vacancy.graph_vacancy
#print axioms Transition.Vacancy.graph_hits
