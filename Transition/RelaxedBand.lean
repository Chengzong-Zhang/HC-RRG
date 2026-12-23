import Transition.RelaxedBudget
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {d n : ℕ} {v C b β s : ℝ} {σ : Bool}

/-- A finite, integer-indexed layer drop, including positivity of the inner layer. -/
def Band (n d : ℕ) (v : ℝ) (w : ℕ → ℝ) :=
  ∃ i j : ℕ, i ≤ j ∧ (j:ℝ) ≤ 5*N n d/L d ∧
    (i:ℝ) + stripRadius d v*N n d/2 ≤ j ∧ 0 < w i ∧
    ∀ k : ℕ, k ≤ j → (k = j ∨ j+1-⌊stripRadius d v*N n d/2⌋₊ ≤ k) →
      w k ≤ exp (-(N n d * height d v / 80)) * w i

theorem profile_band (hb : Budget n d C v) (hs : Scale d s)
    (ht : (σ = true ∧ Turn d s β) ∨ (σ = false ∧ RelaxTurn d s β))
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05) (w : ℕ → ℝ)
    {δ : ℝ} (herr : δ ≤ height d v / 160)
    (h : ∀ j : ℕ, (j:ℝ) ≤ 5*N n d/L d →
        0 < w j ∧ |Real.log (w j)/N n d -
          layerProfile d s (if σ then 1 else 0) (j / N n d) b| ≤ δ) :
    Band n d v w := by
  have hl : 0 < L d := by linarith [hb.hl]
  have hσ : ((if σ then (1:ℝ) else 0) = 1 ∧ Turn d s β) ∨
      ((if σ then (1:ℝ) else 0) = 0 ∧ RelaxTurn d s β) := by
    rcases ht with ⟨rfl,hβ⟩|⟨rfl,hβ⟩ <;> simp [hβ]
  obtain ⟨a,ha⟩ := sigma_exists hb.hd hb.hl hs hσ
  obtain ⟨i,j,hij,hj,hw,hloss⟩ :=
    lattice hl hb.hv hb.hn ha.ha hb.hwidth (fun _ hx => strip_slope ha hb.hv hb.hu hlo hhi hx)
  obtain ⟨hi,hfi⟩ := h i ((Nat.cast_le.mpr hij).trans hj)
  refine ⟨i,j,hij,hj,hw,hi,fun k hk hk' => ?_⟩
  obtain ⟨hp,hfk⟩ := h k ((Nat.cast_le.mpr hk).trans hj)
  refine drop_weight hp hi hb.hn hfk hfi ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hloss k hk hk']) hb.hn.le

theorem short_band (hb : Budget n d C v) (hs : Scale d s)
    (ht : (σ = true ∧ Turn d s β) ∨ (σ = false ∧ RelaxTurn d s β))
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05) (hshort : b ≤ β + power d (-0.1))
    (G : Graph n) (hg : shortLayers G d s σ β C)
    (S : State G) (hS : S.val.card = anchorSize n d s σ) :
    Band n d v (fun j => W G S σ j (exp b)) := by
  have hp : 0 < β := ht.elim (fun h => h.2.1) (fun h => h.2.1)
  exact profile_band hb hs ht hlo hhi _ hb.herr (hg.2 S hS b (by linarith [hb.hv]) hshort)

theorem upper_j (hb : Budget n d C v) {j : ℕ} (hj : (j:ℝ) ≤ 5*N n d/L d) :
    j ≤ n ∧ (j:ℝ) ≤ N n d := by
  have hp : 0 < L d := by linarith [hb.hl]
  have h := hj.trans ((div_le_iff₀ hp).mpr (by
    nlinarith [hb.hl,hb.hn] : 5*N n d ≤ N n d * L d))
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hb.hd
  exact ⟨Nat.cast_le (α:=ℝ) |>.mp (h.trans (div_le_self (Nat.cast_nonneg _) hd)),h⟩

theorem band_thin {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G)
    (hb : Budget n d C v) {z : ℝ} (hz : 0 < z)
    (hsmall : ∀ j : ℕ, (j:ℝ) ≤ 5*N n d/L d →
      ExitPath.mass (hardCore G (fun _ => z)) (basin G S j) ≤ 1/2)
    (hw : Band n d v (fun j => W G S true j z)) :
    ThinCut (hardCore G (fun _ => z))
      (jumpBound G (stripRadius d v*N n d/2)) (N n d * height d v / 320) := by
  obtain ⟨i,j,hij,hj,_,hi,h⟩ := hw
  have hjn := (upper_j hb hj).1
  have h1 := Real.log_le_log (by positivity : 0 < 4*((j:ℝ)+1))
    (show 4*((j:ℝ)+1) ≤ 4*((n:ℝ)+1) by
      linarith [(Nat.cast_le.mpr hjn : (j:ℝ) ≤ n)])
  have h2 : 0 ≤ N n d * height d v := mul_nonneg hb.hn.le (by
    have := hb.hv; unfold height; positivity)
  refine thin_bounded G S hz i j hij (hsmall j hj)
    (sum_drop (fun k => W G S true k z) hi.le (D:=N n d*height d v/80)
      (by linarith [hb.hsize]) ?_)
  exact fun k hk => h k (Finset.mem_Icc.mp hk).2 (Or.inr (Finset.mem_Icc.mp hk).1)
end
end Transition.Relaxed
