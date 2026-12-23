import Transition.SmallActivityLocalLSI
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) {δ : ℝ}

theorem path_dual (hu : ∀ i, 0 < u i) (hδ : 0 < δ) (hb : ∀ X, δ ≤ hardCore G u X)
    (f : State G → ℝ) (X : State G) (t : ℝ) :
    2 * δ * t * (f X - f (emptyState G)) ≤ birthEnergy G u f + X.val.card * δ * t^2 := by
  let D (Y : State G) (v : V) : ℝ := if h : Available G Y v then
    u v * (f (insertState G Y v h) - f Y)^2 else 0
  let cost (Y : State G) := hardCore G u Y * ∑ v, D Y v
  have hd (Y v) : 0 ≤ D Y v := by
    unfold D
    split
    · exact mul_nonneg (hu v).le (sq_nonneg _)
    · rfl
  have hc (Y) : 0 ≤ cost Y :=
    mul_nonneg (hardCore_pos G u hu Y).le (sum_nonneg fun v _ => hd Y v)
  let S (k : ℕ) := univ.filter fun Y : State G => Y.val.card < k
  have h (k : ℕ) (Z : State G) (hk : Z.val.card = k) :
      2*δ*t*(f Z - f (emptyState G)) ≤ (∑ Y ∈ S k, cost Y) + k*δ*t^2 := by
    induction k generalizing Z with
    | zero =>
      have hz : Z = emptyState G := Subtype.ext (card_eq_zero.mp hk)
      rw [hz,sub_self,mul_zero,Nat.cast_zero,zero_mul,zero_mul,add_zero]
      exact sum_nonneg fun Y _ => hc Y
    | succ k ih =>
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Z.val.card by rw [hk]; exact Nat.succ_pos k)
      let Y := eraseState G Z v
      have ha : Available G Y v := by
        refine ⟨by simp [Y, eraseState], ?_⟩
        change G.IsIndepSet (↑(insert v (Z.val.erase v)) : Set V)
        rw [Finset.insert_erase hv]
        exact Z.property
      have he : insertState G Y v ha = Z := Subtype.ext (Finset.insert_erase hv)
      have hy : Y.val.card = k := by simp [Y,eraseState,card_erase_of_mem hv,hk]
      have hμ : hardCore G u Z = u v * hardCore G u Y := by simpa only [he] using hardCore_insert G u Y v ha
      have hedge : δ * (f Z - f Y)^2 ≤ cost Y := by
        refine (mul_le_mul_of_nonneg_right (hb Z) (sq_nonneg _)).trans ?_
        rw [hμ]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (single_le_sum (f:=D Y) (fun i _ => hd Y i) (mem_univ v)) (hardCore_pos G u hu Y).le)
        rw [show D Y v = u v * (f Z - f Y)^2 by simp [D,ha,he]]
        exact le_of_eq (by ring)
      have hsub : insert Y (S k) ⊆ S (k+1) := by
        intro W hw
        simp only [S,mem_filter]
        refine ⟨mem_univ _,?_⟩
        rcases mem_insert.mp hw with rfl|hw
        · exact Nat.lt_succ_of_le hy.le
        · exact Nat.lt_succ_of_lt (mem_filter.mp hw).2
      have hs := sum_le_sum_of_subset_of_nonneg (f:=cost) hsub (fun W _ _ => hc W)
      rw [sum_insert (by simp [S,hy])] at hs
      push_cast
      nlinarith only [hs,ih Y hy,hedge,mul_nonneg hδ.le (sq_nonneg (f Z - f Y - t))]
  exact (h _ X rfl).trans (add_le_add
    (sum_le_sum_of_subset_of_nonneg (f:=cost) (filter_subset _ _) (fun W _ _ => hc W)) le_rfl)

theorem path_variance (hu : ∀ i, 0 < u i) (hδ : 0 < δ) (hb : ∀ X, δ ≤ hardCore G u X)
    (f : State G → ℝ) :
    variance (hardCore G u) f ≤ Fintype.card V / δ * birthEnergy G u f := by
  have hp : IsProbability (hardCore G u) := ⟨fun X => (hardCore_pos G u hu X).le,
    hardCore_sum G u fun i => (hu i).le⟩
  have he := birthEnergy_nonneg G u hu f
  let B := (Fintype.card V:ℝ) / δ * birthEnergy G u f
  have h (X : State G) : (f X - f (emptyState G))^2 ≤ B := by
    by_cases hz : X.val.card = 0
    · rw [show X = emptyState G from Subtype.ext (card_eq_zero.mp hz),sub_self,zero_pow (by decide : 2 ≠ 0)]
      dsimp [B]
      positivity
    let k := (X.val.card:ℝ)
    have hk : 0 < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (show k ≤ (Fintype.card V:ℝ) from
        Nat.cast_le.mpr (card_le_univ X.val)) hδ.le) he)
    have hx := path_dual G u hu hδ hb f X ((f X - f (emptyState G))/k)
    change 2 * δ * _ * _ ≤ _ + k * δ * _ at hx
    have hi := mul_le_mul_of_nonneg_left hx hk.le
    have hj : δ*(f X-f (emptyState G))^2 ≤ k * birthEnergy G u f := by
      rw [mul_add k,show k * (2 * δ * ((f X - f (emptyState G)) / k) *
          (f X - f (emptyState G))) = 2*δ*(f X-f (emptyState G))^2 by field_simp <;> ring,
        show k * (k * δ * ((f X - f (emptyState G))/k)^2) =
          δ*(f X-f (emptyState G))^2 by field_simp <;> ring] at hi
      linarith only [hi]
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm _ δ]
    exact hj
  refine (Small.variance_compare hp f (f (emptyState G))).trans ?_
  have hs := sum_le_sum (s:=univ) fun X _ => mul_le_mul_of_nonneg_left (h X) (hp.1 X)
  rw [← sum_mul,hp.2,one_mul] at hs
  exact hs
end
end Transition.Local
#print axioms Transition.Local.path_variance
