import Transition.SmallActivityClosingCharge
namespace Transition.Closing
open P8Hardcore Finset Real Local Smooth Relative Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z α : ℕ → ℝ}
  {f t : ∀ i, State (G i) → ℝ}

def ratioK {m : ℕ} (H : Graph m) (w : ℝ) (g : State H → ℝ) (k : ℕ) :=
  Trunc.Kt H (fun _ => w) (birthGradient H g) k / birthEnergy H (fun _ => w) g

theorem fixed_upper (hd : 3 ≤ d)
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (hh : RandomMark.Hosts n G)
    (he : ∀ᶠ i in atTop, Euler (G i) (f i) (t i) d (z i) (α i))
    {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ i in atTop, ratioK (G i) (z i) (f i) k ≤ β := by
  obtain ⟨C,hC,h15⟩ := lemma151_proved d hd
  obtain ⟨hest,_,_⟩ := h15 n G z α f t hn ha he
  obtain ⟨_,D₁,_,hD,h17⟩ := RandomMark.eventual_moments d hd
  have hd' : 0 < chargeBound d D₁ := by unfold chargeBound;positivity
  let ε := (β/3)/chargeBound d D₁
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨L,P,hP,hm⟩ := uniform_smoothing hd hε
  let δ := (β/3)/P
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (chargeBound d D₁/δ)
  let T := k+N*(2*(L+2))
  obtain ⟨_,_,hg⟩ := hh T 1 zero_lt_one
  have h0 : Tendsto (fun i => loss d T C*α i) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (loss d T C)
  have h1 : ε*chargeBound d D₁ = β/3 := div_mul_cancel₀ _ hd'.ne'
  have h2 : P*δ = β/3 := mul_div_cancel₀ _ hP.ne'
  filter_upwards [he,hest,hg,h17 n G z α f t hn ha hh he T,
    h0.eventually (ge_mem_nhds (show 0 < β/3 by positivity))] with i he' hest' hg' hb hl
  have hf (X) := (he'.2.2.2.2.2.2 X).1
  have ht : Equation (G i) (fun _ => z i) (f i) (t i) :=
    fun X => (div_eq_iff (hf X).ne').mp (he'.2.2.2.2.2.2 X).2.1
  have hv := finite_cutoff (G i) (fun _ => z i) (f i) (t i)
    (fun _ => RandomMark.activity hd he') (fun _ => he'.2.2.1) hf ht he'.1
    hg'.1 hk he'.2.2.2.1 hC (fun X j h => (hest'.1 X j h).2.1)
    (fun X => (he'.2.2.2.2.2.2 X).2.2) (fun X j h => (hest'.1 X j h).2.2)
    (hm _ _ _ _ _ _ he') hε.le hP.le he'.2.2.2.2.2.1 hb.2 ((div_lt_iff₀ hδ).mp hN)
  refine hv.trans ?_
  rw [h1,h2]
  change β/3 + β/3 + loss d T C*α i ≤ β
  linarith only [hl]

theorem fixed_lower (hd : 3 ≤ d)
    (he : ∀ᶠ i in atTop, Euler (G i) (f i) (t i) d (z i) (α i)) :
    ∀ᶠ i in atTop, ∀ k, 1 ≤ k → 1-1.05*(d:ℝ) ≤ ratioK (G i) (z i) (f i) k := by
  filter_upwards [he] with i he k hk
  let u (_ : Fin (n i)) := z i
  let g := birthGradient (G i) (f i)
  have hu (j) : 0 < u j := RandomMark.activity hd he
  have h1 := Trunc.lower (G i) u g k he.1 hu (fun _ => he.2.2.1) hk
  have h2 := Trunc.Ht_nn (G i) u g k hu
  have h3 : E (G i) u g = birthEnergy (G i) u (f i) := E_gradient _ _ _
  rw [h3] at h1
  unfold ratioK
  rw [le_div_iff₀ he.2.2.2.2.2.1]
  change (1-1.05*(d:ℝ))*birthEnergy (G i) u (f i) ≤ Trunc.Kt (G i) u g k
  linarith only [h1,h2]

theorem limsup_zero {F : ℕ → ℝ} {c : ℝ} (hl : ∀ᶠ i in atTop, c ≤ F i)
    (hu : ∀ β : ℝ, 0 < β → ∀ᶠ i in atTop, F i ≤ β) :
    limsup F atTop ≤ 0 :=
  (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le _ hl) ⟨1,hu 1 zero_lt_one⟩).mpr hu

theorem ls_truncated (hd : 3 ≤ d)
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (hh : RandomMark.Hosts n G)
    (he : ∀ᶠ i in atTop, Euler (G i) (f i) (t i) d (z i) (α i))
    {k : ℕ} (hk : 1 ≤ k) :
    limsup (fun i => ratioK (G i) (z i) (f i) k) atTop ≤ 0 :=
  limsup_zero ((fixed_lower hd he).mono fun i h => h k hk)
    (fun _ hβ => fixed_upper hd hn ha hh he hk hβ)
end
end Transition.Closing
#print axioms Transition.Closing.ls_truncated