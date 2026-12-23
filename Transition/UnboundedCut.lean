import Transition.UnboundedInterior
import Transition.UnboundedProfile
import Transition.RelaxedAnchorBasins
import Transition.UnboundedRim

namespace Transition.Relaxed
noncomputable section
open Classical Finset Filter P8Hardcore Real
set_option maxHeartbeats 1800000

private theorem mass_covered {X : Type*} [Fintype X] {μ : X → ℝ}
    (hμ : IsProbability μ) (A B C : X → Prop) (h : ∀ x, A x → B x ∨ C x) :
    ExitPath.mass μ A ≤ ExitPath.mass μ B + ExitPath.mass μ C := by
  unfold ExitPath.mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases ha : A x
  · rcases h x ha with hb|hc
    · simp [ha,hb,show 0 ≤ (if C x then μ x else 0) by split <;> simp [hμ.1 x]]
    · simp [ha,hc,show 0 ≤ (if B x then μ x else 0) by split <;> simp [hμ.1 x]]
  · rw [if_neg ha]
    exact add_nonneg (by split <;> simp [hμ.1 x]) (by split <;> simp [hμ.1 x])

variable {n d : ℕ} (G : Graph n) (S : State G)

private theorem mass_as_normalized {z : ℝ} (hz : 0 < z) (A : State G → Prop) :
    ExitPath.mass (law G z) A =
      (∑ X with A X, z^X.val.card * ((1+z)⁻¹)^S.val.card) *
        ((1+z)^S.val.card/partition G (fun _ => z)) := by
  rw [mass_filter,sum_mul]
  unfold law
  refine sum_congr rfl fun _ _ => ?_
  simp only [hardCore,weight,prod_const,inv_pow]
  field_simp [ne_of_gt (partition_pos G _ (fun _ => hz.le))]

private theorem wide_mass_lower [NeZero n] {z : ℝ} (hz : 0 < z) (hN : 0 ≤ N n d)
    (hlow : ExitPath.mass (law G z) (lowInterior S 0 ⌊(S.val.card:ℝ)/4⌋₊) ≤
      ((1+z)^S.val.card/partition G (fun _ => z))/2) :
    ((1+z)^S.val.card/partition G (fun _ => z))/2 ≤
      ExitPath.mass (law G z) (wideBasin G S (0.01*N n d)) := by
  have hμ := probability_law G hz
  have hcover (X : State G) (hX : (X.val \ S.val).card = 0) :
      wideBasin G S (0.01*N n d) X ∨ lowInterior S 0 ⌊(S.val.card:ℝ)/4⌋₊ X := by
    by_cases hi : (S.val.card:ℝ)/4 < (X.val ∩ S.val).card
    · exact Or.inl ⟨by rw [hX,Nat.cast_zero]; positivity,hi⟩
    · exact Or.inr ⟨hX.le,Nat.le_floor (le_of_not_gt hi)⟩
  have h := mass_covered hμ _ _ _ hcover
  rw [concrete_rim_mass G S hz,W_zero,one_mul] at h
  linarith only [h,hlow]

theorem wide_anchor_cut {s D z : ℝ} (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hs : Scale d s) (hN : 0 < N n d)
    (hS : S.val.card = coarseSize n d s) (hp : coarseLayers G d s D)
    (he : D*power d (-0.302) ≤ 1) (hz : 1.05 ≤ z)
    (hm : 1.98*L d*N n d ≤ (S.val.card:ℝ))
    (hlarge : log (16:ℝ) ≤ 0.00001*(N n d*L d))
    (hpoly : log ((n:ℝ)+1) ≤ 0.00001*(N n d*L d))
    (hsmall : Transition.mass (law G z) (wideBasin G S (0.01*N n d)) ≤ 1/2) :
    ThinCut (law G z) (jumpBound G (0.005*N n d)) (0.00001*(N n d*L d)) := by
  let Q := wideBasin G S (0.01*N n d)
  let V := fun X : State G => 0.005*N n d ≤ ((X.val \ S.val).card:ℝ) ∧
    ((X.val \ S.val).card:ℝ) ≤ 0.01*N n d
  let J := Icc ⌈0.005*N n d⌉₊ ⌊0.01*N n d⌋₊
  let A := lowInterior S ⌊0.01*N n d⌋₊ ⌊(S.val.card:ℝ)/4+0.005*N n d⌋₊
  let F := (1+z)^S.val.card / partition G (fun _ => z)
  let H := N n d*L d
  change log (16:ℝ) ≤ 0.00001*H at hlarge
  change log ((n:ℝ)+1) ≤ 0.00001*H at hpoly
  have hz₁ : 1 ≤ z := by linarith only [hz]
  have hz' : 0 < z := zero_lt_one.trans_le hz₁
  haveI : NeZero n := ⟨by intro hn; simp [N,hn] at hN⟩
  have hμ := probability_law G hz'
  have hF : 0 < F := div_pos (by positivity) (partition_pos G _ (fun _ => hz'.le))
  have hH : 0 ≤ H := mul_nonneg hN.le (by linarith)
  have h4 : exp (-0.2*H) ≤ 1/2 := by
    apply (Real.log_le_log_iff (exp_pos _) (by norm_num : (0:ℝ)<1/2)).mp
    rw [log_exp,log_div (by norm_num) (by norm_num),log_one]
    linarith only [hlarge,hH,Real.log_le_log (by norm_num : (0:ℝ)<2)
      (by norm_num : (2:ℝ) ≤ 16)]
  have hlow : ExitPath.mass (law G z) A ≤ exp (-0.2*H)*F := by
    rw [mass_as_normalized G S hz']
    exact mul_le_mul_of_nonneg_right (lowInterior_normalized_weight G S hd hL hz₁
      (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) hm) hF.le
  have hbasin : F/2 ≤ ExitPath.mass (law G z) Q := by
    apply wide_mass_lower G S hz' hN.le
    rw [mass_as_normalized G S hz']
    have hh := lowInterior_normalized_weight G S hd hL hz₁
      (j:=0) (k:=⌊(S.val.card:ℝ)/4⌋₊) (by simp; positivity)
      ((Nat.floor_le (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hm
    exact (mul_le_mul_of_nonneg_right (hh.trans h4) hF.le).trans_eq
      (show (1/2:ℝ)*F = F/2 by ring)
  have hext : ExitPath.mass (law G z) V ≤ exp (-0.00002*H)*F := by
    have hmem (X : State G) (hX : V X) : (X.val \ S.val).card ∈ J :=
      mem_Icc.mpr ⟨Nat.ceil_le.mpr hX.1,Nat.le_floor hX.2⟩
    refine (mass_layers hμ V (fun X => (X.val \ S.val).card) J hmem).trans ?_
    have hcard : (J.card:ℝ) ≤ n+1 := by
      have hJ : J ⊆ range (n+1) := by
        intro j hj
        have h := (mem_Icc.mp hj).2
        have hj' : (j:ℝ) ≤ 0.01*N n d :=
          (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
        have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
        have hjn : j ≤ n := Nat.cast_le.mp (hj'.trans
          ((mul_le_of_le_one_left hN.le (by norm_num)).trans
            (div_le_self (Nat.cast_nonneg _) hd')))
        exact mem_range.mpr (Nat.lt_succ_of_le hjn)
      exact_mod_cast (card_le_card hJ).trans_eq (card_range _)
    calc
      _ = ∑ j ∈ J, W G S true j z * F := sum_congr rfl fun j _ => concrete_rim_mass G S hz' j
      _ ≤ ∑ j ∈ J, exp (-0.00003*H)*F := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ hF.le
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
        exact (W_order G S hz' j).trans (wide_exterior_layer G S hd hL hs hN hS hp he hz
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr hlo))
          ((Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))))
      _ = (J.card:ℝ) * exp (-0.00003*H)*F := by simp [mul_assoc]
      _ ≤ exp (-0.00002*H)*F := by
        apply mul_le_mul_of_nonneg_right _ hF.le
        refine (mul_le_mul_of_nonneg_right hcard (exp_nonneg _)).trans ?_
        rw [← exp_log (by positivity : 0 < (n:ℝ)+1),← exp_add,exp_le_exp]
        linarith only [hpoly]
  refine ⟨Q,?_,hsmall,?_⟩
  · rw [mass_bridge]
    exact (half_pos hF).trans_le hbasin
  · rw [mass_bridge,mass_bridge]
    refine (mass_covered hμ (inner (jumpBound G (0.005*N n d)) Q) V A (fun X hx => ?_)).trans ?_
    · have hh := wide_boundary G S (R:=0.01*N n d)
        (A:=jumpBound G (0.005*N n d)) (fun X Y h => by
          rw [jump_eq] at h
          simpa only [show (0.01:ℝ)*N n d/2 = 0.005*N n d by ring] using h) hx
      have hx' : wideBasin G S (0.01*N n d) X := hx.1
      rcases hh with he'|hi'
      · exact Or.inl ⟨by linarith only [he'],hx'.1⟩
      · exact Or.inr ⟨Nat.le_floor hx'.1,Nat.le_floor (by linarith only [hi'])⟩
    refine (add_le_add hext hlow).trans ?_
    have hrate : 2*exp (-0.00002*H) ≤ exp (-0.00001*H)/8 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),
        show 2*exp (-0.00002*H)*8 = 16*exp (-0.00002*H) by ring,
        ← exp_log (by norm_num : (0:ℝ)<16),← exp_add,exp_le_exp]
      linarith only [hlarge]
    have hsum : exp (-0.00002*H)*F + exp (-0.2*H)*F ≤ exp (-0.00001*H)/8*F := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hF.le
      have he' := exp_le_exp.mpr (show -0.2*H ≤ -0.00002*H by linarith only [hH])
      linarith only [he',hrate]
    refine hsum.trans ?_
    calc
      _ = (exp (-0.00001*H)/4)*(F/2) := by ring
      _ ≤ _ := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_left hbasin (by positivity)

end
end Transition.Relaxed
