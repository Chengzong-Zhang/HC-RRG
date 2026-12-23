import P8Hardcore.BinomialMode

namespace Transition
noncomputable section
open Classical P8Hardcore
variable {A : Type*}

theorem mark_condition (S : Finset A) {k : ℕ} (hk : k ≤ S.card)
    (event : Finset A → Prop) :
    let p := (k:ℝ) / S.card
    let P := bernoulliWeight S (fun _ => p)
    (∑ Z ∈ S.powersetCard k, (if event Z then P Z else 0)) /
      (∑ Z ∈ S.powersetCard k, P Z) = uniformSubsetProb S k event := by
  dsimp only
  let p : ℝ := k / (S.card:ℝ)
  let w := p^k * (1-p)^(S.card-k)
  have hw (Z : Finset A) (hZ : Z ∈ S.powersetCard k) :
      bernoulliWeight S (fun _ => p) Z = w := by
    obtain ⟨hZ,hk'⟩ := Finset.mem_powersetCard.mp hZ
    simp only [bernoulliWeight, Finset.prod_const, Finset.card_sdiff hZ, hk', w]
  have hw' : 0 < w := by
    rcases eq_or_lt_of_le hk with he | hlt
    · subst k
      by_cases h : S.card = 0
      · simp [w,h]
      · simp [w,p,div_self (show (S.card:ℝ) ≠ 0 by exact_mod_cast h)]
    · by_cases h : k = 0
      · subst k
        simp [w,p]
      · have hS : (0:ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
        have hp : 0 < p := div_pos (by exact_mod_cast Nat.pos_of_ne_zero h) hS
        have hp' : p < 1 := (div_lt_one hS).mpr (by exact_mod_cast hlt)
        exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  change (∑ Z ∈ S.powersetCard k, if event Z then bernoulliWeight S (fun _ => p) Z else 0) /
    (∑ Z ∈ S.powersetCard k, bernoulliWeight S (fun _ => p) Z) = _
  rw [← Finset.sum_filter]
  conv_rhs => unfold uniformSubsetProb
  have h₁ : (∑ Z ∈ (S.powersetCard k).filter event, bernoulliWeight S (fun _ => p) Z) =
      (((S.powersetCard k).filter event).card:ℝ)*w := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun Z hZ => hw Z (Finset.mem_filter.mp hZ).1
  have h₂ : (∑ Z ∈ S.powersetCard k, bernoulliWeight S (fun _ => p) Z) = (S.card.choose k:ℝ)*w := by
    rw [← Finset.card_powersetCard,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl hw
  rw [h₁,h₂,mul_div_mul_right _ _ hw'.ne']

theorem mark_product (S : Finset A) (p : ℝ) (w : A → ℝ) :
    (∑ Z ∈ S.powerset, bernoulliWeight S (fun _ => p) Z * ∏ a ∈ Z, w a) =
      ∏ a ∈ S, (p*w a+(1-p)) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [Finset.prod_mul_distrib,bernoulliWeight]
  ring

theorem mark_vertex_moment (pool vertex : Finset A) (h : vertex ⊆ pool) (p β : ℝ) :
    (∑ Z ∈ pool.powerset, bernoulliWeight pool (fun _ => p) Z *
        β ^ (Z ∩ vertex).card) = (1-(1-β)*p)^vertex.card := by
  let w (a : A) := if a ∈ vertex then β else 1
  have he (Z : Finset A) : β ^ (Z ∩ vertex).card = ∏ a ∈ Z, w a := by
    rw [← Finset.prod_const]
    simp only [w,Finset.prod_ite,Finset.prod_const_one,mul_one]
    rw [Finset.filter_mem_eq_inter]
  simp only [he,mark_product]
  have hW (x : A) : p*w x+(1-p) = if x ∈ vertex then 1-(1-β)*p else 1 := by
    by_cases hx : x ∈ vertex <;> simp only [w,hx,ite_true,ite_false] <;> ring
  simp only [hW,Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]

theorem mark_vertex_second (pool vertex : Finset A) (h : vertex ⊆ pool) (p β : ℝ) :
    (∑ Z ∈ pool.powerset, bernoulliWeight pool (fun _ => p) Z *
        (β ^ (Z ∩ vertex).card)^2) = (1-(1-β^2)*p)^vertex.card := by
  have he (m : ℕ) : (β^m)^2 = (β^2)^m := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [he]
  exact mark_vertex_moment pool vertex h p (β^2)

end
end Transition
