import Transition.RelaxedInputs
namespace Transition.Relaxed
open P8Hardcore Finset Real
noncomputable section
open Classical
variable {n d : ℕ} (G : Graph n)

/-- Number of independent sets in the layer of the empty anchor. -/
theorem count_next (i : ℕ) :
    ((i:ℝ)+1)*(layers G ∅ true (i+1)).card =
      ∑ B ∈ layers G ∅ true i, ((candidates G ∅ true B).card:ℝ) := by
  simpa [H,insertSum] using last_insertion G ∅ true i (w:=0) (by norm_num)

theorem count_layer {k : ℕ} {r : ℝ} (hr : 0 < r)
    (h : ∀ i < k, ∀ B ∈ layers G ∅ true i,
      ((i:ℝ)+1)*r ≤ (candidates G ∅ true B).card) :
    r^k ≤ (layers G ∅ true k).card := by
  induction k with
  | zero =>
    have hp : ∅ ∈ layers G ∅ true 0 := by simp [layers,SimpleGraph.isIndepSet_iff]
    rw [pow_zero]
    exact_mod_cast card_pos.mpr ⟨_,hp⟩
  | succ i ih =>
    have hh := ih (fun l hl => h l (by omega))
    have he := sum_le_sum (s:=layers G ∅ true i) (h i (by omega))
    rw [sum_const,nsmul_eq_mul,← count_next] at he
    have hp : 0 < (i:ℝ)+1 := by positivity
    apply le_of_mul_le_mul_left _ hp
    rw [pow_succ]
    refine le_trans ?_ he
    exact le_trans (le_of_eq (show
      ((i:ℝ)+1)*(r^i*r) = r^i*(((i:ℝ)+1)*r) by ring))
      (mul_le_mul_of_nonneg_right hh (by positivity))

theorem layer_membership {V : Type} [Fintype V] (G : SimpleGraph V) {B : Finset V} {i : ℕ}
    (h : B ∈ layers G ∅ true i) : B.card = i ∧ G.IsIndepSet (B : Set V) :=
  ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.2 rfl⟩

theorem layer_partition {V : Type} [Fintype V] (G : SimpleGraph V) (i : ℕ) :
    ((layers G ∅ true i).card:ℝ) ≤ partition G (fun _ => 1) := by
  have hs : layers G ∅ true i ⊆ univ.filter (fun B : Finset V =>
      G.IsIndepSet (B : Set V)) := by
    intro B hb
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.2.2 rfl⟩
  have hc : (layers G ∅ true i).card ≤ Fintype.card (State G) := by
    rw [Fintype.card_subtype]
    exact card_le_card hs
  have he : partition G (fun _ => 1) = (Fintype.card (State G):ℝ) := by
    simp [partition,weight]
  rw [he]
  exact_mod_cast hc

def countLevel (n d : ℕ) := ⌊N n d * L d / 16⌋₊

def ManyInsertions (d : ℕ) :=
  ∀ B : Finset (Fin n), G.IsIndepSet (B : Set (Fin n)) → B.card ≤ countLevel n d →
    (n:ℝ)*exp (-(L d)/4)/4 ≤ (candidates G ∅ true B).card

theorem level_afford (hd : 0 < d) (hl : 100000000 ≤ L d) (i : ℕ) (hi : i < countLevel n d) :
    ((i:ℝ)+1)*exp (L d/4) ≤ n * exp (-(L d)/4)/4 := by
  have hp : 0 < L d := by linarith
  have he : ((i:ℝ)+1) ≤ N n d*L d/16 := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by unfold N; positivity))
  refine le_trans (mul_le_mul_of_nonneg_right he (exp_pos _).le) ?_
  have heq : exp (-(L d)/4) = exp (L d/4)*exp (L d/2)/d := by
    rw [← exp_add,← exp_log (by positivity : (0:ℝ)<d),← exp_sub]
    unfold L
    ring_nf
  rw [heq]
  have h : L d ≤ 4*exp (L d/2) := by linarith [add_one_le_exp (L d/2)]
  have hd' : 0 < (d:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left h
    (by unfold N; positivity : 0 ≤ N n d * exp (L d/4))
  rw [show (n:ℝ)*(exp (L d/4)*exp (L d/2)/d)/4 =
    N n d*exp (L d/4)*exp (L d/2)/4 by unfold N; ring]
  linarith only [hh]

theorem count_partition (hd : 0 < d) (hl : 100000000 ≤ L d) (hn : d < n)
    (h : ManyInsertions G d) :
    exp ((1/128)*N n d*(L d)^2) ≤ partition G (fun _ => 1) := by
  have hn' : 1 ≤ N n d := (one_le_div (by positivity : 0 < (d:ℝ))).mpr
    (Nat.cast_le.mpr hn.le)
  have hp : 0 < L d := by linarith
  have hk : N n d * L d / 32 ≤ (countLevel n d:ℝ) := by
    have hh : L d ≤ N n d * L d := le_mul_of_one_le_left hp.le hn'
    unfold countLevel
    linarith [Nat.lt_floor_add_one (N n d * L d/16)]
  refine le_trans ?_ (le_trans (count_layer G (k:=countLevel n d) (exp_pos (L d/4)) ?_)
    (layer_partition G _))
  · rw [← exp_nat_mul,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hk hp.le]
  · intro i hi B hb
    obtain ⟨he,hB⟩ := layer_membership G hb
    exact (level_afford hd hl i hi).trans (h B hB (he.trans_le hi.le))
end
end Transition.Relaxed
