import Transition.ColorPairing
import Transition.LayerProbability
import Transition.ExposureUniform

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ}

def layerColor (S T B : Finset (Fin n)) (i : Fin n) : Fin 4 :=
  if i ∈ T then 0 else if i ∈ S then 1 else if i ∈ B then 2 else 3

def allowedLayerPair (σ : Bool) (a b : Fin 4) : Prop :=
  ¬ ((a ≤ 1 ∧ b ≤ 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
    (σ = true ∧ a = 2 ∧ b = 2))

theorem allowedLayerPair_symm (σ : Bool) (a b : Fin 4) :
    allowedLayerPair σ a b ↔ allowedLayerPair σ b a := by
  unfold allowedLayerPair
  tauto

theorem layerColor_mem_S {S T B : Finset (Fin n)} (hT : T ⊆ S) (i : Fin n) :
    layerColor S T B i ≤ 1 ↔ i ∈ S := by
  unfold layerColor
  split_ifs with ht hs hb
  · exact iff_of_true (by decide) (hT ht)
  · simp [hs]
  · exact iff_of_false (by decide) hs
  · exact iff_of_false (by decide) hs

theorem layerColor_mem_T (S T B : Finset (Fin n)) (i : Fin n) :
    layerColor S T B i = 0 ↔ i ∈ T := by
  unfold layerColor
  split_ifs <;> simp_all

theorem layerColor_mem_B {S T B : Finset (Fin n)} (hT : T ⊆ S) (hB : Disjoint S B) (i : Fin n) :
    layerColor S T B i = 2 ↔ i ∈ B := by
  unfold layerColor
  split_ifs with ht hs hb
  · exact iff_of_false (by decide) (disjoint_left.mp hB (hT ht))
  · exact iff_of_false (by decide) (disjoint_left.mp hB hs)
  · simp [hb]
  · exact iff_of_false (by decide) hb

theorem layerColor_mem_Sdiff {S T B : Finset (Fin n)} (i : Fin n) :
    layerColor S T B i = 1 ↔ i ∈ S \ T := by
  unfold layerColor
  split_ifs <;> simp_all

theorem colorCount_stubs {C : Type} [Fintype C] (f : Fin n → C) (c : C) :
    colorCount (fun x : Stub n d => f x.1) c = colorCount f c * d := by
  let e : {x : Stub n d // f x.1 = c} ≃ ({i : Fin n // f i = c} × Fin d) :=
    ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2),
      fun x => ⟨(x.1.val,x.2),x.1.property⟩,fun _ => rfl,fun _ => rfl⟩
  unfold colorCount
  exact (Fintype.card_congr e).trans (by rw [Fintype.card_prod,Fintype.card_fin])

theorem layer_pair_mass (σ : Bool) (u : Fin 4 → ℝ) :
    (∑ c : Fin 4 × Fin 4, if allowedLayerPair σ c.1 c.2 then u c.1*u c.2 else 0) =
      (∑ a, u a)^2 - ((u 0+u 1)^2 + 2*u 0*u 2 + (if σ then u 2^2 else 0)) := by
  cases σ <;>
    simp [Fintype.sum_prod_type,Fin.sum_univ_succ,allowedLayerPair] <;> ring

def layerAdmissible (S T B : Finset (Fin n)) (σ : Bool) (p : Pairing n d) : Prop :=
  noInternalPairs S p ∧
    (∀ x : Stub n d, x.1 ∈ T → (p.val x).1 ∉ B) ∧
    (σ = true → noInternalPairs B p)

set_option maxHeartbeats 3200000 in
theorem layer_admissible_color (S T B : Finset (Fin n)) (hT : T ⊆ S) (hB : Disjoint S B)
    (σ : Bool) (p : Pairing n d) :
    layerAdmissible S T B σ p ↔
      ∀ x : Stub n d, allowedLayerPair σ (layerColor S T B x.1) (layerColor S T B (p.val x).1) := by
  simp only [allowedLayerPair,layerColor_mem_S hT,layerColor_mem_T,layerColor_mem_B hT hB]
  constructor
  · rintro ⟨hs,ht,hb⟩ x (h | h | h | h)
    · exact hs x h.1 h.2
    · exact ht x h.1 h.2
    · exact ht (p.val x) h.2 (by rw [p.property.1]; exact h.1)
    · exact hb h.1 x h.2.1 h.2.2
  · intro h
    exact ⟨fun x hx hy => h x (Or.inl ⟨hx,hy⟩),
      fun x hx hy => h x (Or.inr (Or.inl ⟨hx,hy⟩)),
      fun hσ x hx hy => h x (Or.inr (Or.inr (Or.inr ⟨hσ,hx,hy⟩)))⟩

theorem colorCount_eq_card (f : Fin n → Fin 4) (c : Fin 4) (S : Finset (Fin n))
    (hs : ∀ i, f i = c ↔ i ∈ S) : colorCount f c = S.card := by
  rw [colorCount, Fintype.card_subtype]
  congr 1
  ext i
  simp [hs]

theorem color_event_bound {A C P : Type} [Fintype A] [Fintype C] [Fintype P]
    (e : P ≃ P8Hardcore.Pairing A) (f : A → C) (ok : C → C → Prop)
    (hs : ∀ a b, ok a b ↔ ok b a) (he : Even (Fintype.card A))
    (test : P → Prop) (ht : ∀ p, test p ↔ ∀ x, ok (f x) (f ((e p).val x))) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A
    (∑ p, if test p then (1:ℝ) else 0) / Fintype.card P ≤
      ((Fintype.card A : ℝ)+1)^Fintype.card C *
        (∑ c : C × C, if ok c.1 c.2 then u c.1 * u c.2 else 0)^(Fintype.card A / 2) := by
  refine le_trans (le_of_eq ?_) (pairing_color_bound_even f ok hs he)
  apply congrArg₂ (· / ·)
  · exact Fintype.sum_equiv e _ _ fun p => if_congr (ht p) rfl rfl
  · exact congrArg (fun n : ℕ => (n:ℝ)) (Fintype.card_congr e)

set_option maxHeartbeats 1500000 in
theorem four_color_probability (S T B : Finset (Fin n)) (hT : T ⊆ S) (hB : Disjoint S B)
    (σ : Bool) (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (layerAdmissible S T B σ) ≤
      ((n:ℝ)*d+1)^4 *
        (1 - ((S.card:ℝ)^2 + 2*T.card*B.card + (if σ then (B.card:ℝ)^2 else 0))/n^2)^(n*d/2) := by
  let f (x : Stub n d) := layerColor S T B x.1
  let u (c : Fin 4) := (colorCount f c : ℝ)/ Fintype.card (Stub n d)
  have hc : Fintype.card (Stub n d) = n*d := by simp
  have hp := color_event_bound (pairingEquiv n d) f (allowedLayerPair σ) (allowedLayerPair_symm σ)
    (by rwa [hc]) (layerAdmissible S T B σ) (fun p => layer_admissible_color S T B hT hB σ p)
  dsimp only at hp
  change _ ≤ ((Fintype.card (Stub n d):ℝ)+1)^Fintype.card (Fin 4) *
    (∑ c : Fin 4 × Fin 4, if allowedLayerPair σ c.1 c.2 then u c.1 * u c.2 else 0)^
      (Fintype.card (Stub n d)/2) at hp
  have hU (c : Fin 4) : u c = (colorCount (layerColor S T B) c:ℝ)/n := by
    dsimp only [u,f]
    rw [hc, colorCount_stubs, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _
      (Nat.cast_ne_zero.mpr hd.ne')]
  have hsum : ∑ c, u c = 1 := by
    simp only [u, ← sum_div, ← Nat.cast_sum, sum_colorCount]
    exact div_self (by rw [hc]; positivity)
  have h0 : u 0 = T.card/n := by
    rw [hU, colorCount_eq_card _ _ T (layerColor_mem_T S T B)]
  have h1 : u 1 = ((S \ T).card:ℝ)/n := by
    rw [hU,colorCount_eq_card _ _ (S \ T) layerColor_mem_Sdiff]
  have h2 : u 2 = B.card/n := by
    rw [hU,colorCount_eq_card _ _ B (layerColor_mem_B hT hB)]
  have h01 : u 0+u 1 = (S.card:ℝ)/n := by
    rw [h0,h1,card_sdiff hT,Nat.cast_sub (card_le_card hT)]
    ring
  rw [layer_pair_mass,hsum,h01,h0,h2,hc,Fintype.card_fin,Nat.cast_mul] at hp
  rw [pairingProb_as_mean]
  refine hp.trans_eq ?_
  apply congrArg ((((n:ℝ)*d+1)^4) * ·)
  apply congrArg (· ^ (n*d/2))
  cases σ <;> simp <;> ring

set_option maxHeartbeats 3200000 in
theorem four_color_exponential (S T B : Finset (Fin n)) (hT : T ⊆ S) (hB : Disjoint S B)
    (σ : Bool) (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (layerAdmissible S T B σ) ≤
      ((n:ℝ)*d+1)^4 *
        Real.exp (-((S.card:ℝ)^2 + 2*T.card*B.card + (if σ then (B.card:ℝ)^2 else 0))/
          (2*((n:ℝ)/d))) := by
  refine (four_color_probability S T B hT hB σ hn hd he).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a : ℝ := ((S.card:ℝ)^2 + 2*T.card*B.card + (if σ then (B.card:ℝ)^2 else 0))/n^2
  change (1-a)^(n*d/2) ≤ _
  have hbase : 0 ≤ 1-a := by
    let m : ℝ := S.card
    let t : ℝ := T.card
    let j : ℝ := B.card
    have htm : t ≤ m := Nat.cast_le.mpr (card_le_card hT)
    have hsum : m+j ≤ n := by
      have h := card_le_univ (S ∪ B)
      rw [card_union_of_disjoint hB, Fintype.card_fin] at h
      dsimp only [m,j]
      exact_mod_cast h
    have hb : m^2+2*t*j+(if σ then j^2 else 0) ≤ (n:ℝ)^2 := by
      have h := pow_le_pow_left₀ (show 0 ≤ m+j by dsimp [m,j]; positivity) hsum 2
      have ht := mul_le_mul_of_nonneg_right htm (show 0 ≤ j by dsimp [j]; positivity)
      cases σ <;> simp at * <;> nlinarith [sq_nonneg j]
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n:ℝ)^2)).mpr hb)
  calc
    _ ≤ Real.exp (-a)^(n*d/2) := pow_le_pow_left₀ hbase
      (by linarith only [Real.add_one_le_exp (-a)]) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hnd : ((n*d/2:ℕ):ℝ) = (n:ℝ)*d/2 := by
        have h₂ : n*d/2*2 = n*d := by obtain ⟨q,hq⟩ := he; omega
        have h₃ := congrArg (fun k : ℕ => (k:ℝ)) h₂
        push_cast at h₃
        linarith only [h₃]
      rw [hnd]
      dsimp [a]
      field_simp
      <;> ring

end
end Transition
