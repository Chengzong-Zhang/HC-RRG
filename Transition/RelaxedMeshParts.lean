import Transition.RelaxedUpperCost
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {s δ E a : ℝ}

def UpperLayers (G : Graph n) (σ : Bool) (d : ℕ) (s δ β E : ℝ) :=
  ∀ S : State G, S.val.card = ⌊(s-δ)*N n d⌋₊ →
  ∀ b ∈ mesh d β, ∀ j : ℕ, j ≤ n →
    H G S.val σ j (exp b) ≤ exp (N n d*E) * refMass S.val σ j (N n d) (b-j/N n d)



def UpperMeshEstimates : Prop :=
  ∀ (d : ℕ) (s δ a E : ℝ) (σ : Bool) (β : ℝ), 0 < d → 100000000 ≤ L d →
    Scale d s → 0 < δ → 0 < a → 2*δ*(1+L d) ≤ E-a →
    WithHighProbabilityDegree d fun _ G => UpperLayers G σ d s δ β E

def focus (d : ℕ) (σ : Bool) := if σ then power d (-(2/3)) else zeta d / L d

def CoarseUpper : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
  ∀ s, Scale d s → ∀ σ : Bool, UpperLayers G σ d s (power d (-0.33))
      (Real.log 1.05) (2*power d (-0.302))

def FineUpper : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
  ∀ s, Scale d s → ∀ β, ∀ σ : Bool, (if σ then Turn d s β else RelaxTurn d s β) →
    UpperLayers G σ d s (focus d σ) (β+power d (-0.1)) (5*zeta d)

theorem coarse_upper_of_estimates (h : UpperMeshEstimates) : CoarseUpper := by
  filter_upwards [large_degree,coarse_rate] with d hd hr
  obtain ⟨t,ht,_⟩ := scale_exists_bounds hd.1 hd.2
  have h1 := hd.1
  have hσ (σ : Bool) := h d t (power d (-0.33)) (power d (-0.302)) (2*power d (-0.302))
    σ (Real.log 1.05) h1 hd.2 ht (by unfold power; positivity)
    (by unfold power; positivity) (by linarith)
  refine whp_pair (hσ true) (hσ false) ?_
  intro n _ G hg hf s hs σ
  rw [scale_unique h1 hs ht]
  cases σ
  · exact hf
  · exact hg

theorem fine_upper_of_estimates (h : UpperMeshEstimates) : FineUpper := by
  filter_upwards [large_degree,ordered_thresholds] with d hd ho
  obtain ⟨t,ht,_⟩ := scale_exists_bounds hd.1 hd.2
  obtain ⟨⟨b,hb,hb'⟩,⟨c,hc,hc'⟩,_⟩ := ho t ht
  have h1 := hd.1
  have h2 : 0 < L d := by linarith [hd.2]
  have h3 : 0 < zeta d := by unfold zeta; positivity
  have hσ (σ : Bool) (β : ℝ) := h d t (focus d σ) (zeta d) (5*zeta d)
    σ (β+power d (-0.1)) h1 hd.2 ht
    (by unfold focus; split <;> simp only [power,zeta] <;> positivity)
    h3 (by unfold focus; linarith [fine_rate h1 hd.2 σ])
  refine whp_pair (hσ true b) (hσ false c) ?_
  intro n _ G hg hf s hs
  rw [scale_unique h1 hs ht]
  intro β σ hβ
  cases σ
  · rw [hc' β hβ]
    exact hf
  · rw [hb' β hβ]
    exact hg

def LowerLayers (G : Graph n) (σ : Bool) (d : ℕ) (s δ β J η ρ : ℝ) :=
  ∀ S : State G, S.val.card = ⌊(s-δ)*N n d⌋₊ →
  ∀ b ∈ mesh d β, ∀ j : ℕ, (j:ℝ) ≤ J*N n d →
    ∀ i < j, badMass G S.val σ i (N n d) η (b-j/N n d+((i:ℝ)+1)/N n d) ≤
      exp (-(N n d*ρ)) * refMass S.val σ i (N n d) (b-j/N n d)

theorem merge_mesh {G : Graph n} {σ : Bool} {β J η ρ : ℝ}
    (hd : 0 < d) (hJ : J ≤ 1) (hu : UpperLayers G σ d s δ β E)
    (hl : LowerLayers G σ d s δ β J η ρ) (S : State G) (hS : S.val.card = ⌊(s-δ)*N n d⌋₊) :
    MeshLayers G S σ d β J η E ρ := by
  intro b hb j hj
  have h1 : N n d ≤ n := div_le_self (by positivity) (by exact_mod_cast hd)
  have h2 : j ≤ n := Nat.cast_le (α:=ℝ) |>.mp
    ((hj.trans (mul_le_of_le_one_left (by unfold N; positivity) hJ)).trans h1)
  exact ⟨hu S hS b hb j h2,hl S hS b hb j hj⟩

def CoarseLower : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
  ∀ s, Scale d s → ∀ σ : Bool, LowerLayers G σ d s (power d (-0.33)) (Real.log 1.05)
    0.09 (power d (-0.302)) (power d (-0.15))

def FineLower : Prop := ∃ B R : ℝ, 0 < B ∧ 60*B+1 ≤ R ∧
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
    ∀ s, Scale d s → ∀ β, ∀ σ : Bool, (if σ then Turn d s β else RelaxTurn d s β) →
    LowerLayers G σ d s (focus d σ) (β+power d (-0.1)) (5/L d) (B*L d*zeta d) (R*zeta d)

theorem coarse_mesh_of_parts (hu : CoarseUpper) (hl : CoarseLower) : CoarseMesh := by
  filter_upwards [hu,hl,large_degree] with d h1 h2 hd
  exact whp_pair h1 h2 (fun _ _ _ a b s hs σ =>
    merge_mesh hd.1 (by norm_num) (a s hs σ) (b s hs σ))

theorem fine_mesh_of_parts (hu : FineUpper) (hl : FineLower) : ShortMesh := by
  obtain ⟨B,R,hB,hR,he⟩ := hl
  refine ⟨5,B,R,by norm_num,hB,hR,?_⟩
  filter_upwards [hu,he,large_degree] with d h1 h2 hd
  have hJ : 5/L d ≤ 1 := (div_le_one (by linarith [hd.2] : 0 < L d)).mpr (by linarith [hd.2])
  exact whp_pair h1 h2 (fun _ _ _ a b s hs β σ ht =>
    merge_mesh hd.1 hJ (a s hs β σ ht) (b s hs β σ ht))
end
end Transition.Relaxed
