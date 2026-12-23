import Transition.RelaxedAnchorAsym
namespace Transition.Relaxed
open Real Filter
noncomputable section
open Classical
variable {n d m : ℕ} {K ε : ℝ}
variable (T : Finset (Fin n) → Pairing n d → Prop)

def twoReach (m : ℕ) (K : ℝ) (q : Pairing n d) :=
  ∃ k : ℕ, (k:ℝ) ≤ switchRadius d K * Real.sqrt ((n:ℝ)*Real.log n) ∧
    ∃ p : Pairing n d, coexist T m p ∧ Reach (fun r => r = p) q k ∧
      ∃ B : Finset (Fin n), B.card ≤ 4*k ∧ ∀ i : Stub n d, i.1 ∉ B → q.val i = p.val i

theorem reachable_one {E : Pairing n d → Prop} {q : Pairing n d} {k : ℕ} (h : Reach E q k) :
    ∃ p : Pairing n d, E p ∧ Reach (fun r => r = p) q k := by
  induction h with
  | base p hp => exact ⟨p,hp,.base p rfl⟩
  | step q k x y _ ih =>
    obtain ⟨p,hp,hr⟩ := ih
    exact ⟨p,hp,.step _ _ x y hr⟩

theorem two_reach_of (hE : ∃ p, coexist T m p) (q : Pairing n d)
    (h : (switchDist hE q:ℝ) ≤ switchRadius d K * Real.sqrt ((n:ℝ)*Real.log n)) :
    twoReach T m K q := by
  obtain ⟨p,hp,hr⟩ := reachable_one (switchDist_reach hE q)
  obtain ⟨p',he,hb⟩ := agree_off hr
  exact ⟨_,h,p,hp,hr,he ▸ hb⟩

theorem two_reach_bound (hn : 100000000 ≤ (n:ℝ)) (hd : 0 < d) (he : Even (n*d))
    (h : RateScale d ((m:ℝ)/n)) (ht : passRate T m ((n:ℝ)^(-K)))
    (hsmall : 4*momentPoly n d m * exp ((n:ℝ)*(-((m:ℝ)/n)^4)) ≤ ((n:ℝ)^(-K))^2) :
    uniformFunctionPairingProb n d (fun q => ¬twoReach T m K q) ≤ 4*anchorConst d/n := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hn₀ := Nat.cast_pos (α:=ℝ) |>.mp hn'
  have hD := momentPoly_pos n d m
  have hα : 0 < ((n:ℝ)^(-K))^2 := by positivity
  have hP := coexist_prob T hn₀ hd he h ht (by positivity) hsmall
  have hE := witness_of_prob ((div_pos hα (by positivity)).trans_le hP)
  obtain ⟨hu,hb⟩ := switch_parameter (d:=d) (K:=K) hn
  have hm := (switch_tail hE (Real.sqrt_nonneg _) hu _).trans hb
  have h1 := pairingProb_mono (n:=n) (d:=d) (test:=fun q => ¬twoReach T m K q)
      (test':=fun q => switchRadius d K * Real.sqrt ((n:ℝ)*Real.log n) ≤ (switchDist hE q:ℝ))
      (fun q hq => (lt_of_not_ge (fun h' => hq (two_reach_of T hE q h'))).le)
  have h2 := (mul_le_mul h1 hP (by positivity) (by unfold uniformFunctionPairingProb; positivity)).trans hm
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : uniformFunctionPairingProb n d (fun q => ¬twoReach T m K q) ≤
      4*momentPoly n d m / (n:ℝ)^16 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hα
    linarith only [h2]
  have hm' := density_half hn₀ h
  refine h3.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (momentPoly_bound hn₀ hd (show m ≤ n by omega))
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans_eq ?_)
  field_simp
  ring

end
end Transition.Relaxed
