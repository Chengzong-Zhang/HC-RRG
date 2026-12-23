import Transition.SmallActivityClosingFixed
namespace Transition.Closing
open P8Hardcore Finset Real Local Smooth Relative Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z α : ℕ → ℝ}
  {f t : ∀ i, State (G i) → ℝ}

theorem choose_slow (F : ℕ → ℕ → ℝ)
    (hh : ∀ m : ℕ, 2 ≤ m → ∀ᶠ i in atTop, F i m ≤ (m:ℝ)⁻¹) :
    ∃ k : ℕ → ℕ, (∀ i, 2 ≤ k i) ∧ Tendsto k atTop atTop ∧
      ∀ᶠ i in atTop, F i (k i) ≤ (k i:ℝ)⁻¹ := by
  let P (i m : ℕ) := F i m ≤ (m:ℝ)⁻¹
  let r (i : ℕ) := Nat.findGreatest (P i) i
  refine ⟨fun i => max 2 (r i),fun _ => le_max_left _ _,?_,?_⟩
  · refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (max 2 m),hh (max 2 m) (le_max_left _ _)] with i hi h
    have hm : max 2 m ≤ r i := Nat.le_findGreatest hi (show P i _ from h)
    exact (le_max_right _ _).trans (hm.trans (le_max_right _ _))
  filter_upwards [eventually_ge_atTop 2,hh 2 le_rfl] with i hi h
  have hm : 2 ≤ r i := Nat.le_findGreatest hi (show P i 2 from h)
  rw [max_eq_right hm]
  exact Nat.findGreatest_spec hi (show P i 2 from h)

def rawField (G : Graph d) (z : ℝ) (f : State G → ℝ) :=
  Angle.normalized G (fun _ => z) f

def truncF (G : Graph d) (z : ℝ) (g : Field G) (k : ℕ) :=
  Angle.trunc G (fun _ => z) g (some k)

def UnitAngular (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (z : ℕ → ℝ)
    (g : ∀ i, Field (G i)) :=
  let u := RandomMark.uniform n z
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    Legal (G i) (g i) ∧ E (G i) (u i) (g i) = 1 ∧
      mean (hardCore (G i) (u i)) (fun X => Angle.rad (G i) (u i) (g i) X ^ 2) = 1 ∧
      0 ≤ Angle.I (G i) (u i) (g i) ∧ Angle.I (G i) (u i) (g i) ≤ C) ∧
  Tendsto (fun i => birthEnergy (G i) (u i) (Angle.rad (G i) (u i) (g i)) / (n i:ℝ)) atTop (𝓝 0)

theorem grad_unit (hd : 3 ≤ d)
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, Euler (G i) (f i) (t i) d (z i) (α i)) :
    UnitAngular n G z (fun i => rawField (G i) (z i) (f i)) := by
  obtain ⟨C,hC,h15⟩ := lemma151_proved d hd
  obtain ⟨hest,hroot,_⟩ := h15 n G z α f t hn ha he
  let u := RandomMark.uniform n z
  let g (i) := rawField (G i) (z i) (f i)
  refine ⟨⟨C,zero_lt_one.trans_le hC,?_⟩,?_⟩
  · filter_upwards [he,hest] with i h h'
    have hu (j) : 0 < u i j := RandomMark.activity hd h
    have hA := h.2.2.2.2.2.1
    obtain ⟨hl,hE,_,_,hI,_⟩ := Angle.normalized_gradient (G i) (u i) hu (f i)
      (fun X => (h.2.2.2.2.2.2 X).1) hA
    refine ⟨hl,hE,?_,Angle.I_nonneg _ _ _ hu,hI.trans ((div_le_iff₀ hA).mpr h'.2.2)⟩
    change mean (hardCore (G i) (u i)) (fun X => Angle.rad (G i) (u i) (g i) X ^ 2) = 1
    simp only [Angle.rad_sq (G i) (u i) (g i) hu]
    exact (Amp.state_E _ _ _).symm.trans hE
  refine hroot.congr' ?_
  filter_upwards [he] with i h
  have hu (j) : 0 < u i j := RandomMark.activity hd h
  obtain ⟨_,_,_,hD,_,_⟩ := Angle.normalized_gradient (G i) (u i) hu (f i)
    (fun X => (h.2.2.2.2.2.2 X).1) h.2.2.2.2.2.1
  change rootEnergy (G i) (u i) (f i) / ((n i:ℝ)*birthEnergy (G i) (u i) (f i)) =
    birthEnergy (G i) (u i) (Angle.rad (G i) (u i) (Angle.normalized (G i) (u i) (f i))) / (n i:ℝ)
  rw [hD]
  unfold rootEnergy rootMass
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem normalized_eq (hd : 3 ≤ d)
    (he : ∀ᶠ i in atTop, Euler (G i) (f i) (t i) d (z i) (α i)) :
    ∀ᶠ i in atTop, ∀ k, 1 ≤ k →
      truncF (G i) (z i) (rawField (G i) (z i) (f i)) k = ratioK (G i) (z i) (f i) k := by
  filter_upwards [he] with i h k hk
  have hu (_j : Fin (n i)) : 0 < z i := RandomMark.activity hd h
  obtain ⟨_,_,_,_,_,hK⟩ := Angle.normalized_gradient (G i) (fun _ => z i) hu (f i)
    (fun X => (h.2.2.2.2.2.2 X).1) h.2.2.2.2.2.1
  unfold truncF rawField ratioK
  rw [hK,Trunc.Kt_eq _ _ _ _ hk]
  rfl
end
end Transition.Closing
#print axioms Transition.Closing.grad_unit
#print axioms Transition.Closing.normalized_eq