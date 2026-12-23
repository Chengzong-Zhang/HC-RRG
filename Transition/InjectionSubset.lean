import Transition.InjectionLaw

namespace Transition
noncomputable section
open Classical
variable {U C : Type*} [Fintype U] [Fintype C]

def subsetOfInjection (R : Finset U) (f : U ↪ C) :
    {Z : Finset C // Z.card = R.card} := ⟨R.map f,Finset.card_map f⟩

theorem subsets_permutation (S T : Finset C) (h : S.card = T.card) :
    ∃ π : Equiv.Perm C, S.map π.toEmbedding = T := by
  let e : {x : C // x ∈ S} ≃ {x : C // x ∈ T} :=
    S.equivFin.trans ((finCongr h).trans T.equivFin.symm)
  let π : Equiv.Perm C := e.extendSubtype
  refine ⟨π,Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map,h])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact e.extendSubtype_mem y hy

theorem injection_subset_fiber_card (R : Finset U) (S T : {Z : Finset C // Z.card = R.card}) :
    Fintype.card {f : U ↪ C // subsetOfInjection R f = S} =
      Fintype.card {f : U ↪ C // subsetOfInjection R f = T} := by
  obtain ⟨π,hπ⟩ := subsets_permutation S.val T.val (S.property.trans T.property.symm)
  have hπ' : T.val.map π.symm.toEmbedding = S.val := by
    rw [← hπ,Finset.map_map]
    have he : π.toEmbedding.trans π.symm.toEmbedding = Function.Embedding.refl C :=
      Function.Embedding.ext fun _ => π.symm_apply_apply _
    rw [he,Finset.map_refl]
  let e : {f : U ↪ C // subsetOfInjection R f = S} ≃
      {f : U ↪ C // subsetOfInjection R f = T} :=
    ⟨fun f => ⟨f.val.trans π.toEmbedding,Subtype.ext (by
      change R.map (f.val.trans π.toEmbedding) = T.val
      rw [← Finset.map_map,show R.map f.val = S.val from congrArg Subtype.val f.property,hπ])⟩,
     fun f => ⟨f.val.trans π.symm.toEmbedding,Subtype.ext (by
      change R.map (f.val.trans π.symm.toEmbedding) = S.val
      rw [← Finset.map_map,show R.map f.val = T.val from congrArg Subtype.val f.property,hπ'])⟩,
     fun f => Subtype.ext (Function.Embedding.ext fun _ => π.symm_apply_apply _),
     fun f => Subtype.ext (Function.Embedding.ext fun _ => π.apply_symm_apply _)⟩
  exact Fintype.card_congr e

theorem uniform_injection_subset [Nonempty (U ↪ C)] (R : Finset U)
    (F : Finset C → ℝ) :
    (∑ f : U ↪ C, F (R.map f)) / Fintype.card (U ↪ C) =
      (∑ Z ∈ (Finset.univ : Finset C).powersetCard R.card, F Z) /
        (Fintype.card C).choose R.card := by
  let i₀ : U ↪ C := Classical.arbitrary _
  let T := subsetOfInjection R i₀
  let W := {Z : Finset C // Z.card = R.card}
  let k := Fintype.card {f : U ↪ C // subsetOfInjection R f = T}
  have hk : (0:ℝ) < k := by
    letI : Nonempty {f : U ↪ C // subsetOfInjection R f = T} := ⟨⟨i₀,rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hs (G : Finset C → ℝ) :
      (∑ f : U ↪ C, G (R.map f)) =
        (k:ℝ) * ∑ Z ∈ (Finset.univ : Finset C).powersetCard R.card, G Z := by
    have hsum : (∑ f : U ↪ C, G (R.map f)) = (k:ℝ) * ∑ Z : W, G Z.val := by
      change (∑ f, (fun Z : W => G Z.val) (subsetOfInjection R f)) = _
      rw [← Finset.sum_fiberwise' Finset.univ (subsetOfInjection R) (fun Z : W => G Z.val),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,
        injection_subset_fiber_card R Z T]
    rw [hsum,Finset.sum_subtype (p:=fun Z => Z.card = R.card) ((Finset.univ : Finset C).powersetCard R.card)
      (fun Z => by simp) G]
  have hc := hs (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Finset.card_powersetCard] at hc
  rw [hs,hc,mul_div_mul_left _ _ hk.ne']

end
end Transition
