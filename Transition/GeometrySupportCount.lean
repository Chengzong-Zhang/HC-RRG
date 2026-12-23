import Transition.GeometryWitness

namespace Transition
noncomputable section
open P8Hardcore Finset Real Classical
variable {n d : ℕ} {G : Graph n} {κ s K : ℝ}

theorem joint_upper_count (hprop : JointProperty d κ n G)
    (hd : 0 < d) (hL : 100000000 ≤ L d) (hN : 1 ≤ N n d)
    (hκ : 0 < κ) (hK : κ*K ≤ 0.001) (S : Finset (Fin n))
    (hdeg : ∀ i ∈ S, ∑ j ∈ S, adjacencyEntry G i j ≤ K) :
    S.card/N n d ≤ 2.01*L d := by
  have hN' : 0 < N n d := by linarith
  obtain ⟨s,hs,_,hs'⟩ := scale_exists_bounds hd hL
  have hpow : power d (-κ/3) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd : (1:ℝ) ≤ d) (by linarith)
  by_contra! hf
  let m := ⌊2.01*L d*N n d⌋₊
  have hm : m ≤ S.card := Nat.le_of_lt ((Nat.floor_lt (by
    have hl : 0 < L d := by linarith
    positivity : 0 ≤ 2.01*L d*N n d)).mpr ((lt_div_iff₀ hN').mp hf))
  obtain ⟨U,hU,hcard⟩ := exists_subset_card_eq hm
  have hl : 0 < L d := by linarith
  have h₁ : 2.009*L d ≤ U.card/N n d := by
    rw [hcard,le_div_iff₀ hN']
    have ht : 2.01*L d*N n d < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [ht,mul_le_mul_of_nonneg_right hL hN'.le,hN]
  have h₂ : U.card/N n d ≤ 2.01*L d := by
    rw [hcard,div_le_iff₀ hN']
    exact Nat.floor_le (by positivity)
  have h₃ : cutCount G U U ≤ K*U.card := by
    calc
      _ ≤ ∑ _i ∈ U, K := by
        apply sum_le_sum
        intro i hi
        exact (sum_le_sum_of_subset_of_nonneg hU (fun j _ _ => by
          unfold adjacencyEntry; split <;> norm_num)).trans (hdeg i (hU hi))
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have h₄ : 2*κ*(cutCount G U U/(2*N n d)) ≤ 0.001*(U.card/N n d) := by
    calc
      _ ≤ 2*κ*(K*U.card/(2*N n d)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₃ (by positivity)) (by positivity)
      _ = κ*K*(U.card/N n d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  have h := hprop s hs U ∅ (by simp) (by linarith) (by linarith) (by simp [cutCount])
  rw [card_empty,Nat.cast_zero,zero_div,zero_div,add_zero] at h
  linarith only [h,h₁,h₄,hs',hpow,hL]

end
end Transition
#print axioms Transition.joint_upper_count
