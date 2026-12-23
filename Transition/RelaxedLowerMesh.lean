import Transition.RelaxedWindow
import Transition.RelaxedLowerMarkov
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {σ : Bool} {J η s δ β E R ρ : ℝ}

def lower_test (σ : Bool) (J η s δ ρ : ℝ) (n d : ℕ) (b : ℝ) (j i : ℕ)
    (p : Transition.Pairing n d) :=
  let m := ⌊(s-δ)*N n d⌋₊
  (j:ℝ) ≤ J*N n d ∧ i < j ∧ exp (-(N n d*ρ))*refAt n d m i σ (b-j/N n d) ≤
    lost σ m i η (b-j/N n d) p

theorem lower_test_prob (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 < δ) (hη : 0 ≤ η) (hE : 2*δ*(1+L d)+ρ+E ≤ R)
    (hf : FiberWindow d σ J η s δ β R) :
    ∀ᶠ n : ℕ in atTop, Even (n*d) → ∀ b ∈ mesh d β, ∀ j ∈ range (n+1),
      ∀ i ∈ range (n+1), uniformFunctionPairingProb n d (lower_test σ J η s δ ρ n d b j i) ≤
      ((n:ℝ)*d+1)^4*exp (-(N n d*E)) := by
  filter_upwards [ready_eventually hd hδ hδ,hf] with n hr hw he b hb j _ i _
  by_cases h : (j:ℝ) ≤ J*N n d ∧ i < j
  · exact (pairingProb_mono (fun _ t => t.2.2)).trans
      (lost_markov hd hL hs hδ hη hE hr he rfl (hw he b hb j h.1 i h.2))
  have hn : ∀ p, ¬lower_test σ J η s δ ρ n d b j i p :=
    fun _ t => h ⟨t.1,t.2.1⟩
  rw [pairingProb_as_mean]
  simp only [if_neg (hn _),sum_const_zero,zero_div]
  positivity

theorem lower_test_witness (p : SimpleFunctionPairing n d) (hd : 0 < d) (hJ : J ≤ 1)
    (h : ¬ (Enough (graphOfPairing p).val d J η →
      LowerLayers (graphOfPairing p).val σ d s δ β J η ρ)) :
    ∃ b ∈ mesh d β, ∃ j ∈ range (n+1), ∃ i ∈ range (n+1), lower_test σ J η s δ ρ n d b j i p.val := by
  obtain ⟨hf,hf'⟩ := _root_.not_imp.mp h
  unfold LowerLayers at hf'
  push_neg at hf'
  obtain ⟨S,hS,b,hb,j,hj,i,hi,ht⟩ := hf'
  have h1 : N n d ≤ n := div_le_self (by positivity) (by exact_mod_cast hd)
  have h2 : j ≤ n := Nat.cast_le (α:=ℝ) |>.mp
    ((hj.trans (mul_le_of_le_one_left (by unfold N; positivity) hJ)).trans h1)
  refine ⟨b,hb,j,mem_range.mpr (by omega),i,mem_range.mpr (by omega),hj,hi,?_⟩
  rw [refAt_eq S.val hS]
  exact ht.le.trans (bad_simple p S σ _ hS ((Nat.cast_le.mpr hi.le).trans hj) hf)

theorem lower_whp (hd : 1000 ≤ d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 < δ) (hη : 0 < η) (he : η ≤ 1) (hJ : 0 ≤ J) (hu : J ≤ 0.09)
    (hc : 32*(1+J*L d) ≤ (d:ℝ)*η^2) (hp : 0 < E) (hE : 2*δ*(1+L d)+ρ+E ≤ R)
    (hf : FiberWindow d σ J η s δ β R) :
    WithHighProbabilityDegree d fun _ G => LowerLayers G σ d s δ β J η ρ := by
  have hd' : 0 < d := by omega
  have hi : WithHighProbabilityDegree d fun _ G =>
      Enough G d J η → LowerLayers G σ d s δ β J η ρ :=
    mesh_whp hd' hp β _ (fun n => lower_test σ J η s δ ρ n d)
      (fun _ p => lower_test_witness p hd' (by linarith)) (lower_test_prob hd' hL hs hδ hη.le hE hf)
  exact whp_pair hi (enough_whp hd (by linarith) hη he hJ hu hc) (fun _ _ _ h k => h k)
end
end Transition.Relaxed
