import Transition.SmallActivityLocalLower
namespace Transition.Spread
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : State G → ℝ)

open Filter Topology

theorem choose_level {A D : ℝ} {h : ℕ → ℝ}
    (hh : ∀ b < D, ∃ k, b < h k) (ht : 0 ≤ A + D) {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (s : ℝ), 0 < s ∧ -ε < A + h k / (1+s) := by
  obtain ⟨k,hk⟩ := hh (D-ε/2) (by linarith)
  have hh' : Tendsto (fun s : ℝ => A + h k / (1+s)) (𝓝[>] 0) (𝓝 (A+h k)) := by
    have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 : Tendsto (fun s : ℝ => 1+s) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add h0
    simpa using (tendsto_const_nhds (x:=A)).add
      ((tendsto_const_nhds (x:=h k)).div h1 one_ne_zero)
  obtain ⟨s,hs,hval⟩ := (eventually_mem_nhdsWithin.and
    (hh'.eventually (lt_mem_nhds (show -ε < A+h k by linarith)))).exists
  exact ⟨k,s,hs,hval⟩

/-- Deterministic limit step for br:diff. The unresolved weak-limit input
must supply the three limits of the rooted statistics and the tree bound. -/
theorem diffuse_of_limits {d : ℕ} {M a e b D : ℝ} (hm : 0 ≤ M)
    (J : ∀ m, Graph m) (v : ℕ → ℝ) (f : ∀ m, Field (J m))
    (r : ∀ m, State (J m) → ℝ) (T : ℕ → Option ℕ) (h : ℕ → ℝ)
    (hgraph : ∀ᶠ m in atTop, 0 < v m ∧ DegreeLE (J m) d ∧
      Diffuse (J m) (fun _ => v m) (f m) (r m) M)
    (hT : ∀ k, ∀ᶠ m in atTop, ∀ t, T m = some t → k ≤ t)
    (hv : Tendsto v atTop (𝓝 a))
    (hdr : Tendsto (fun m => birthEnergy (J m) (fun _ => v m) (r m) / m) atTop (𝓝 0))
    (hen : Tendsto (fun m => E (J m) (fun _ => v m) (f m)) atTop (𝓝 e))
    (hadj : Tendsto (fun m => adjacencyTransfer (J m) (fun _ => v m) (f m) (r m))
      atTop (𝓝 b))
    (hdif : ∀ k, Tendsto (fun m => energyTransfer (J m) (fun _ => v m) (f m) (r m) k)
      atTop (𝓝 (h k)))
    (hD : ∀ t < D, ∃ k, t < h k)
    (htree : e/4 ≤ (1+a)*e+b+D) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      E (J m) (fun _ => v m) (f m)/4 - ε ≤ Angle.trunc (J m) (fun _ => v m) (f m) (T m) := by
  intro ε he
  obtain ⟨k,s,hs,hk⟩ := choose_level (A:=(1+a)*e+b-e/4) hD (by linarith) he
  let C := (1+1/s)*((d:ℝ)+1)^k*M
  have hmain := (((tendsto_const_nhds (x:=(1:ℝ))).add hv).mul hen).add hadj
  have hsecond := ((hdif k).sub ((tendsto_const_nhds (x:=C)).mul hdr)).div_const (1+s)
  have ht := (hen.div_const 4).sub (tendsto_const_nhds (x:=ε))
  have hlim := ht.eventually_lt (hmain.add hsecond) (by simp only [mul_zero,sub_zero]; linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),hgraph,hT k,hlim] with m hm' hG hcut hn
  exact hn.le.trans (local_lower (J m) (f m) (r m) hG.1 hm hs hG.2.2 hG.2.1 hcut hm')
end
end Transition.Spread
#print axioms Transition.Spread.diffuse_of_limits
