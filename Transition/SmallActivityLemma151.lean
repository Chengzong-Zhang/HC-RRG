import Transition.SmallActivityRegular
namespace Transition
open P8Hardcore Finset Real Local Relative Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem relative_vanish {n : ℕ → ℕ} {α A H : ℕ → ℝ} {B C : ℝ}
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (hh : ∀ᶠ k in atTop, 0 < A k ∧ 0 ≤ H k ∧
      H k ≤ (B*n k*α k+C) * A k) :
    Tendsto (fun k => H k / ((n k : ℝ) * A k)) atTop (𝓝 0) := by
  have hn' := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn).inv_tendsto_atTop
  have hp : Tendsto (fun k => B * α k + C * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (ha.const_mul B).add (hn'.const_mul C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
  · filter_upwards [hh] with k hk
    exact div_nonneg hk.2.1 (mul_nonneg (Nat.cast_nonneg _) hk.1.le)
  filter_upwards [hh,hn.eventually (eventually_gt_atTop (0:ℕ))] with k hk hn0
  have h0 : 0 < (n k:ℝ) := Nat.cast_pos.mpr hn0
  rw [div_le_iff₀ (mul_pos h0 hk.1)]
  exact hk.2.2.trans_eq (by field_simp; ring)

def Lemma151 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) →
      (∀ᶠ k in atTop, Euler (G k) (f k) (t k) d (z k) (α k)) →
      let w := fun k (_ : Fin (n k)) => z k
      let A := fun k => birthEnergy (G k) (w k) (f k)
      (∀ᶠ k in atTop, Estimates (G k) (f k) (t k) (z k) (α k) C) ∧
      Tendsto (fun k => rootEnergy (G k) (w k) (f k) / ((n k:ℝ)*A k)) atTop (𝓝 0) ∧
      Tendsto (fun k => second (G k) (w k) (f k) / ((n k:ℝ)*A k)) atTop (𝓝 0)

theorem lemma151_proved : Lemma151 := by
  intro d hd
  let C := Relative.constant d
  have hc : 1 ≤ C := by
    unfold C Relative.constant
    linarith [sq_nonneg (d:ℝ),Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨C,hc,?_⟩
  intro n G z α f t hn ha he
  let w := fun k (_ : Fin (n k)) => z k
  let A := fun k => birthEnergy (G k) (w k) (f k)
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := ha.eventually (gt_mem_nhds (show 0 < 1/(8*(d:ℝ)) by positivity))
  refine ⟨?_,relative_vanish (B:=4*C) (C:=C) hn ha ?_,
    relative_vanish (B:=8*C) (C:=2*C+2*C^2) hn ha ?_⟩
  · filter_upwards [he,hh] with k hk hk'
    exact (regular _ _ _ hd hk hk'.le).1
  · filter_upwards [he,hh] with k hk hk'
    have hz : 0 < z k := lt_of_lt_of_le (by positivity) hk.2.1
    exact ⟨hk.2.2.2.2.2.1,birthEnergy_nonneg _ _ (fun _ => hz) _,
      (regular _ _ _ hd hk hk'.le).2.1⟩
  filter_upwards [he,hh] with k hk hk'
  have hz : 0 < z k := lt_of_lt_of_le (by positivity) hk.2.1
  refine ⟨hk.2.2.2.2.2.1,?_,?_⟩
  · unfold second mean
    refine sum_nonneg fun X _ => mul_nonneg (mul_nonneg (sq_nonneg _)
      (hardCore_pos _ _ (fun _ => hz) X).le) (sq_nonneg _)
  rw [← add_assoc]
  exact (regular _ _ _ hd hk hk'.le).2.2
end
end Transition
#print axioms Transition.lemma151_proved