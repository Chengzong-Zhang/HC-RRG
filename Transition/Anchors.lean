import Transition.Inputs
import Transition.Scales
import Transition.ScaleRoot
import Transition.Clock
namespace Transition
open Real Filter P8Hardcore
noncomputable section
open Classical

def anchorSize (n d : ℕ) (s : ℝ) (σ : Bool) :=
  ⌊(s - if σ then power d (-(2/3)) else zeta d / L d) * N n d⌋₊

theorem fine_order {d : ℕ} (hd : 0 < d) (hL : 100000000 ≤ L d) :
    power d (-(2/3)) ≤ zeta d / L d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl : 0 < L d := by linarith
  unfold zeta power
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_div (by positivity) hl.ne',
    Real.log_rpow hp, Real.log_rpow (by positivity), Real.log_mul hp.ne' hl.ne']
  rw [show Real.log d = L d by rfl]
  linarith [log_large hL]

theorem budget_eventually {C : ℝ} (hc : 0 < C) :
    ∀ᶠ d : ℕ in atTop, C*(L d)^2/d ≤ power d (-(2/3)) := by
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_degree, hl.eventually (eventually_ge_atTop (10 * Real.log C))] with d hd ha
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hb := hd.2
  have hL : 0 < L d := by linarith
  unfold power
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_div (by positivity) hp.ne',
    Real.log_mul hc.ne' (by positivity), Real.log_pow, Real.log_rpow hp]
  have he : Real.log d = L d := rfl
  rw [he]
  norm_num
  linarith [log_large hb]

theorem independent_subset {n : ℕ} (G : Graph n) {k : ℕ}
    (hk : k ≤ maximumSize G) : ∃ S : State G, S.val.card = k := by
  obtain ⟨X,_,he⟩ := Finset.exists_mem_eq_sup
    (s := (Finset.univ : Finset (State G))) ⟨emptyState G, Finset.mem_univ _⟩
    (fun Y => Y.val.card)
  obtain ⟨S,hs,hk'⟩ := Finset.exists_subset_card_eq (s := X.val) (hk.trans he.le)
  exact ⟨⟨S,X.property.mono (fun _ h => hs h)⟩,hk'⟩

def FineAnchors : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
  ∀ s, Scale d s → anchorSize n d s false ≤ anchorSize n d s true ∧
    ∀ σ, ∃ S : State G, S.val.card = anchorSize n d s σ

theorem anchors_of_sharp (h : SharpIndependence) : FineAnchors := by
  obtain ⟨C,hc,ha⟩ := h
  filter_upwards [ha,large_degree,budget_eventually hc] with d hA hd hbudget
  intro ε hε
  obtain ⟨m,hm⟩ := hA ε hε
  refine ⟨m,fun n hn he hdn => (hm n hn he hdn).trans (prob_mono (fun G hG s hs => ?_))⟩
  have hd' := hd.1
  have hn' : 0 < n := by omega
  have hp : 0 < N n d := by unfold N; positivity
  have horder : anchorSize n d s false ≤ anchorSize n d s true := by
    simp only [anchorSize, Bool.false_eq_true, if_false, if_true]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_left (fine_order hd' hd.2) s) hp.le)
  have hu : anchorSize n d s true ≤ maximumSize G := by
    have hh := (le_div_iff₀ hp).mp (hG s hs)
    have ht := (mul_le_mul_of_nonneg_right (sub_le_sub_left hbudget s) hp.le).trans hh
    simpa [anchorSize] using Nat.floor_mono ht
  refine ⟨horder,fun σ => independent_subset G ?_⟩
  cases σ
  · exact horder.trans hu
  · exact hu
end
end Transition
