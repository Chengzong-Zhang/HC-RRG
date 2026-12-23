import Transition.BarrierGraphLower
import Transition.ShortProfileProved
import Transition.BarrierUpper

namespace Transition.Relaxed
noncomputable section
open Classical P8Hardcore Filter Real
open scoped Topology

def Lower192Fine : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ WithHighProbabilityDegree d fun n G =>
      ∀ s B, Scale d s → Turn d s B → ∀ b, b ≤ Real.log 1.05 →
        0 < b-B → b-B ≤ power d (-0.1) →
        Rates G d b (fun y => barrier d s b - C*zeta d - τ n ≤ y)

theorem fine_lower192_of_anchors (ha : FineAnchors) : Lower192Fine := by
  obtain ⟨C,hC,hp⟩ := short_anchor_profiles_proved
  refine ⟨2*C,by positivity,?_⟩
  have hZ := graph_estimates independence_upper_proved partition_lower_proved
  filter_upwards [ha,hp,hZ,large_degree,
    (log_times_power (by norm_num : (0.001:ℝ) < 0.1)).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ) < 0.01))] with d ha hp hz hd hz'
  have hL : 0 < L d := by linarith [hd.2]
  have hzoom : power d (-0.1) ≤ 0.01/L d := (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hz')
  refine ⟨_,barrier_rounding_limit d,?_⟩
  have hA := whp_and ha (whp_and hp hz)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd.1
  let T := 2*exp (2*L d+1)+1
  have hT : 1 ≤ T := by dsimp [T]; linarith [exp_nonneg (2*L d+1)]
  refine whp_upgrade hA ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T*d))]
    with n hn G hG s B hs hB b hu hv hshort
  have hN' : T ≤ N n d := (le_div_iff₀ hd').mpr hn
  have hN : 0 < N n d := zero_lt_one.trans_le (hT.trans hN')
  have hnn : 0 < n := Nat.cast_pos.mp ((mul_pos (zero_lt_one.trans_le hT) hd').trans_le hn)
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hnn
  have hs' := (scale_sandwich hd.1 hd.2 hs).2.1
  have hsize : 2*exp (s+1) ≤ N n d := by
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add_right hs' 1))
      (by norm_num : (0:ℝ) ≤ 2)
    exact he.trans (by dsimp [T] at hN'; linarith)
  have hlog : Real.log 2 ≤ N n d*L d := by
    have he := mul_le_mul (hT.trans hN') (show 1 ≤ L d by linarith [hd.2])
      zero_le_one hN.le
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨S,hS⟩ := (hG.1 s hs).2 true
  have hr := short_barrier_rate_lower G S hd.1 hd.2 hs hB hv hu hshort (hshort.trans hzoom)
    hN hsize hlog hS ((hG.2.1 s hs B).1 hB) (hG.2.2 s hs).1.1
  simpa only [mul_assoc] using hr

theorem first_time_unique {n : ℕ} {G : Graph n} {z ε : ℝ} {t u : ℕ}
    (ht : First G z ε t) (hu : First G z ε u) : t = u := by
  refine le_antisymm (le_of_not_gt fun h => ht.2 u h hu.1)
    (le_of_not_gt fun h => hu.2 t h ht.1)

theorem rates_intersection {n d : ℕ} {G : Graph n} {b : ℝ} {A B : ℝ → Prop}
    (ha : Rates G d b A) (hb : Rates G d b B) :
    Rates G d b (fun x => A x ∧ B x) := by
  obtain ⟨hg,t,ht,hp,ha₁,ha₂⟩ := ha
  obtain ⟨_,u,hu,_,hb₁,hb₂⟩ := hb
  rw [← first_time_unique ht hu] at hb₁
  exact ⟨hg,t,ht,hp,⟨ha₁,hb₁⟩,⟨ha₂,hb₂⟩⟩

theorem barrier_sandwich_of_estimates {c : ℝ} (hc : 0 < c) (hc' : c < 0.01)
    (hcL : Lower192Coarse) (hfL : Lower192Fine) (hU : Upper192 c) :
    BarrierSandwich := by
  obtain ⟨D,hD,hD'⟩ := hcL
  obtain ⟨C,hC,hC'⟩ := hfL
  refine ⟨c,max D C,hc,hc',hD.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hD',hC',hU,large_degree] with d hD hC hU hd
  obtain ⟨τD,hτD,hD⟩ := hD
  obtain ⟨τC,hτC,hC⟩ := hC
  obtain ⟨τU,hτU,hU⟩ := hU
  refine ⟨fun n => max (max (τD n) (τC n)) (τU n),by simpa using (hτD.max hτC).max hτU,?_⟩
  refine whp_pair (whp_and hD hC) hU ?_
  intro n _ G hl hu s B hs hB b hb hb'
  have hD := hl.1 s B hs hB b hb hb'
  have hU := hu s B hs hB b hb hb'
  have hDc := mul_le_mul_of_nonneg_right (le_max_left D C)
    (show 0 ≤ power d (-0.302) by unfold power; positivity)
  have hL : 0 ≤ L d := by linarith [hd.2]
  have hCc := mul_le_mul_of_nonneg_right (le_max_right D C)
    (show 0 ≤ zeta d by unfold zeta; positivity)
  have hDl : τD n ≤ max (max (τD n) (τC n)) (τU n) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hCl : τC n ≤ max (max (τD n) (τC n)) (τU n) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hUl : τU n ≤ max (max (τD n) (τC n)) (τU n) := le_max_right _ _
  by_cases hv : 0 < b-B ∧ b-B ≤ power d (-0.1)
  · have hC := hl.2 s B hs hB b hb' hv.1 hv.2
    refine rates_mono (rates_intersection (rates_intersection hD hC) hU) (fun _ hy => ?_)
    exact ⟨by linarith only [hy.1.1,hDc,hDl],
      fun _ _ => by linarith only [hy.1.2,hCc,hCl],
      by linarith only [hy.2,hUl]⟩
  · refine rates_mono (rates_intersection hD hU) (fun _ hy => ?_)
    exact ⟨by linarith only [hy.1,hDc,hDl],
      fun hp hp' => False.elim (hv ⟨hp,hp'⟩),
      by linarith only [hy.2,hUl]⟩

theorem theorem192_of_anchors_and_spectral {c : ℝ} (hc : 0 < c) (hc' : c < 0.01)
    (ha : FineAnchors) (hs : SpectralProfileInput c) : Theorem192 :=
  rate_of_sandwich (barrier_sandwich_of_estimates hc hc' coarse_lower192_proved
    (fine_lower192_of_anchors ha) (upper192_of_profiles hc hs))

end
end Transition.Relaxed
