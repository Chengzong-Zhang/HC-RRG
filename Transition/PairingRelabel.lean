import P8Hardcore.Pairing
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Transition
noncomputable section
open Classical P8Hardcore
variable {A : Type*} [Fintype A]

theorem pair_cycleType (p : P8Hardcore.Pairing A) :
    p.val.cycleType = Multiset.replicate (Fintype.card A / 2) 2 := by
  have he (k : ℕ) (hk : k ∈ p.val.cycleType) : k = 2 := by
    have hp : p.val^2 = 1 := by
      ext x
      rw [pow_two]
      exact p.property.1 x
    have h₂ := (Equiv.Perm.dvd_of_mem_cycleType hk).trans (orderOf_dvd_of_pow_eq_one hp)
    exact le_antisymm (Nat.le_of_dvd (by decide) h₂) (Equiv.Perm.one_lt_of_mem_cycleType hk)
  have hm : p.val.cycleType = Multiset.replicate p.val.cycleType.card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl,fun k hk => he k hk⟩
  have hs : p.val.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support,p.property.2 x]
  have h := p.val.sum_cycleType
  rw [hs,Finset.card_univ,hm,Multiset.sum_replicate,nsmul_eq_mul] at h
  have hc : Fintype.card A / 2 = p.val.cycleType.card := by
    calc
      Fintype.card A / 2 = (p.val.cycleType.card * 2) / 2 := by
        exact congrArg (fun k : ℕ => k / 2) (by simpa only [Nat.cast_id] using h.symm)
      _ = p.val.cycleType.card := by simp
  rw [hc]
  exact hm

theorem relabel_transitive (p q : P8Hardcore.Pairing A) :
    ∃ e : Equiv.Perm A, P8Hardcore.Pairing.relabel e p = q := by
  obtain ⟨e,he⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((pair_cycleType p).trans (pair_cycleType q).symm))
  refine ⟨e,Subtype.ext ?_⟩
  exact he

theorem relabel_mul (e f : Equiv.Perm A) (p : P8Hardcore.Pairing A) :
    P8Hardcore.Pairing.relabel (e*f) p =
      P8Hardcore.Pairing.relabel e (P8Hardcore.Pairing.relabel f p) := by
  apply Subtype.ext
  ext x
  simp only [P8Hardcore.Pairing.relabel_apply,Equiv.Perm.mul_apply]
  rfl

theorem relabel_equal_fibers (p q q' : P8Hardcore.Pairing A) :
    Fintype.card {e : Equiv.Perm A // P8Hardcore.Pairing.relabel e p = q} =
      Fintype.card {e : Equiv.Perm A // P8Hardcore.Pairing.relabel e p = q'} := by
  obtain ⟨f,hf⟩ := relabel_transitive q q'
  have hi : P8Hardcore.Pairing.relabel f.symm q' = q := by
    rw [← hf, P8Hardcore.Pairing.relabel_symm]
  let e : Equiv.Perm A ≃ Equiv.Perm A := Equiv.mulLeft f
  apply Fintype.card_congr (e.subtypeEquiv ?_)
  intro g
  change P8Hardcore.Pairing.relabel g p = q ↔ P8Hardcore.Pairing.relabel (f*g) p = q'
  rw [relabel_mul]
  refine ⟨fun h => h ▸ hf,fun h => ?_⟩
  calc
    _ = P8Hardcore.Pairing.relabel f.symm (P8Hardcore.Pairing.relabel f
        (P8Hardcore.Pairing.relabel g p)) := (P8Hardcore.Pairing.relabel_symm _ _).symm
    _ = _ := h ▸ hi

/-- Uniform relabeling of any fixed pairing is the uniform matching law. -/
theorem uniform_relabel (p : P8Hardcore.Pairing A) (F : P8Hardcore.Pairing A → ℝ) :
    (∑ e : Equiv.Perm A, F (P8Hardcore.Pairing.relabel e p)) / Fintype.card (Equiv.Perm A) =
      (∑ q, F q) / Fintype.card (P8Hardcore.Pairing A) := by
  let K := Fintype.card {e : Equiv.Perm A // P8Hardcore.Pairing.relabel e p = p}
  have hK : (0:ℝ) < K := by
    letI : Nonempty {e : Equiv.Perm A // P8Hardcore.Pairing.relabel e p = p} :=
      ⟨⟨1,Subtype.ext (Equiv.ext fun _ => rfl)⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h (G : P8Hardcore.Pairing A → ℝ) :
      (∑ e : Equiv.Perm A, G (P8Hardcore.Pairing.relabel e p)) = (K:ℝ) * ∑ q, G q := by
    rw [← Finset.sum_fiberwise' Finset.univ (fun e => P8Hardcore.Pairing.relabel e p) G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,relabel_equal_fibers p q p]
  have hc := h (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one] at hc
  rw [h,hc,mul_div_mul_left _ _ hK.ne']

end
end Transition
