import Transition.GeometryVacancyGraph

namespace Transition.Vacancy
noncomputable section
open Classical Finset P8Hardcore
variable {n d : ℕ} {C : Type}

theorem outFlag_iff (H : Finset (Fin n)) (x : Stub n d) :
    outFlag (splitSlots H d) x = if x.1 ∉ H then 1 else 0 := by
  rcases x with ⟨i,j⟩
  by_cases hi : i ∈ H <;> simp [outFlag,splitSlots,hi]

theorem external_degree {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)}
    (hp : Realizes G p) (H : Finset (Fin n)) (i : Fin n) :
    (∑ k : Fin d, outFlag (splitSlots H d) (p.val (i,k))) = (d:ℝ)-degreeInto G H i := by
  have h : (univ.filter fun k : Fin d => (p.val (i,k)).1 ∈ H).card = degreeInto G H i := by
    unfold degreeInto
    apply card_bij (fun k _ => (p.val (i,k)).1)
    · exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).2,(hp.2 _ _).mpr ⟨k,rfl⟩⟩
    · exact fun _ _ _ _ he => hp.1 i he
    · intro j hj
      obtain ⟨hH,hj'⟩ := mem_filter.mp hj
      obtain ⟨k,hk⟩ := (hp.2 _ _).mp hj'
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,by rw [hk]; exact hH⟩,hk⟩
  have h₁ (k : Fin d) : outFlag (splitSlots H d) (p.val (i,k)) =
      1-(if (p.val (i,k)).1 ∈ H then (1:ℝ) else 0) := by
    rw [outFlag_iff]
    by_cases hx : (p.val (i,k)).1 ∈ H <;> simp [hx]
  rw [sum_congr rfl (fun k _ => h₁ k),sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,sum_boole,h]

def graphSlot (G : Graph n) (d : ℕ) (H : Finset (Fin n)) (f : Fin n → C)
    (r : C → ℝ) :=
  (∑ i ∈ H, ((d:ℝ)-degreeInto G H i)*r (f i)) / ((n-H.card:ℕ)*d:ℝ)

theorem graph_slot_eq [Fintype C] [NeZero d] {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)}
    (hp : Realizes G p) (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (r : C → ℝ) (hb : r blank = 0) :
    expectation (slotLaw (splitSlots H d) (vertexColor H d f) blank p) r =
      graphSlot G d H f r := by
  have h := outside_moment (splitSlots H d) (vertexColor H d f) blank p r hb
  have hh : Fintype.card (Outside H) = n-H.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin]
  have hc : 0 < ((n-H.card:ℕ):ℝ)*d := by
    rw [← hh,← Nat.cast_mul]
    exact Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos (NeZero.pos _))
  unfold graphSlot slotLaw
  apply (eq_div_iff hc.ne').mpr
  rw [mul_comm]
  rw [Fintype.card_prod,hh,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type] at h
  refine h.trans ?_
  rw [← sum_attach H]
  apply sum_congr rfl
  intro i _
  change (∑ j : Fin d, outFlag (splitSlots H d) (p.val (i.val,j))*r (f i.val)) = _
  rw [← sum_mul,external_degree hp]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.graph_slot_eq
